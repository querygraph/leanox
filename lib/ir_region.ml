(* Compacted regions: Lean's CompactedRegion.read.

   Lean maps an .olean part and uses its objects in place. So does
   LeanOx: a part is read once into an immutable string and its root is
   a packed value (Ir_value.Packed), read where it lies and decoded only
   as far as a runtime function looks. The bytes never change, so every
   domain shares one copy without locks. A .server or .private part
   points into the parts loaded before it, its dependencies. *)
open Ir_value

(* Parts loaded in this process, by path, with their roots. *)
let regions : (string,region * value) Hashtbl.t = Hashtbl.create 64
let lock = Mutex.create ()

let find path = Mutex.protect lock (fun () -> Hashtbl.find_opt regions path)

let read path deps =
  match find path with
  | Some r -> r
  | None ->
      let deps = List.map (fun d -> match find d with
        | Some (r,_) -> r
        | None -> fail "%s: dependency region %s is not loaded" path d) deps in
      let part = Compact.part path in
      let region = {part;deps} in
      let r = region,Region.pointer region (Int64.of_int part.root) in
      Mutex.protect lock (fun () ->
        match Hashtbl.find_opt regions path with
        | Some r -> r
        | None -> Hashtbl.replace regions path r; r)

(* CompactedRegion: its path and root, then the usize fields size,
   baseAddr and bufferOffset, then isMemoryMapped. *)
let region_value path (r:region) root =
  let s = Bytes.make 25 '\000' in
  Bytes.set_int64_le s 0 (Int64.of_int (String.length r.part.data));
  Bytes.set_int64_le s 8 (Int64.of_int r.part.base);
  with_scalars 0 [|Str path;root|] s

(* Saving: Lean's CompactedRegion.save writes the object graph of a
   value as a compacted region mapped at an address derived from the key,
   so that it loads in place. The graph is walked once, sharing by
   identity (Compact_write also shares equal constructors and strings).
   Values read from a region are copied like the rest. A Compactor
   remembers what earlier parts wrote, so later parts of one module point
   into them, and where the next part goes. *)
type foreign += Compactor of { written : (int,int64) Hashtbl.t; mutable next : int64 }

let save ~path ~key data prev =
  let written,base = match prev with
    | Some (Compactor c) -> c.written,c.next
    | Some _ -> fail "expected a compactor"
    | None ->
        (* Lean_hash.base: the key's hash, below 0x7f0000000000, 64 KiB aligned. *)
        let hash = if is_ctor key then u64_of key 0 else 1723L in
        Hashtbl.create 4096,Int64.logand (Int64.unsigned_rem hash 0x7f0000000000L) (-65536L) in
  let h = Compact_write.create ~origin:(Int64.add base 96L) () in
  let scalar_ctor tag b = Compact_write.ctor h tag [] ~extra:b in
  let rec write v = match v with
    | Int z ->
        if Z.sign z >= 0 then Compact_write.nat h z
        else if Z.geq z (Z.of_int (-0x80000000)) then
          (* Lean's small Int: the 32-bit pattern, boxed. *)
          Compact_write.box (Z.to_int z land 0xffffffff)
        else fail "CompactedRegion.save: integer %s out of range" (Z.to_string z)
    | _ ->
        let k = address v in
        match Hashtbl.find_opt written k with
        | Some p -> p
        | None ->
            let p = object_ v in
            Hashtbl.replace written k p; p
  and object_ v = match v with
    | Packed _ when is_ctor v -> ctor v
    | Packed _ -> object_ (view v)
    | Obj _ -> ctor v
    | Str s -> Compact_write.string h s
    | Float f -> let b = Bytes.create 8 in Bytes.set_int64_le b 0 (Int64.bits_of_float f);
        scalar_ctor 0 (Bytes.to_string b)
    | Array a -> Compact_write.array h (List.map write (Array.to_list (Varray.to_array a)))
    | Bytes s ->
        let n = String.length s in
        let addr = Compact_write.header h 1 1 248 in
        Compact_write.raw h (Int64.of_int n); Compact_write.raw h (Int64.of_int n);
        Buffer.add_string h.data s; Compact_write.pad h n;
        addr
    | Thunk t ->
        let value = write (Lazy.force t) in
        let addr = Compact_write.header h 24 0 251 in
        Compact_write.field h value; Compact_write.raw h 0L;
        addr
    | Int _ -> assert false
    | Closure _ -> fail "CompactedRegion.save: closures are not supported (allowClosures)"
    | v -> fail "CompactedRegion.save: cannot compact a %s" (kind v)
  and ctor v =
    let n = Ir_objects.fields v in
    let fields = List.init n (fun i -> write (field_of v i)) in
    let b,start,len = scalars_of v in
    Compact_write.ctor h (tag_of v) fields ~extra:(Bytes.sub_string b start len) in
  let root = write data in
  Out_channel.with_open_bin path (fun oc ->
    output_bytes oc (Compact_write.preamble base root);
    Buffer.output_buffer oc h.data);
  let next = Int64.logand (Int64.add (Compact_write.position h) 65535L) (-65536L) in
  Compactor {written;next}

let path_of v = match field_of v 0 with
  | Str path -> path
  | v -> fail "expected a compacted region, found a %s" (kind v)

let resolve name : (context -> value list -> value option) option =
  match name with
  | "Lean.CompactedRegion.read" -> Some (fun _ -> function
      | [Str path;Array deps] ->
          Some (Ir_os.result (fun () ->
            let deps = List.map path_of (Array.to_list (Varray.to_array deps)) in
            let r,root = try read path deps
              with Failure msg -> raise (Ir_os.Lean_error (Ir_os.user_error msg)) in
            obj 0 [|root;region_value path r root|]))
      | _ -> None)
  | "Lean.CompactedRegion.save" -> Some (fun _ -> function
      | [Str path;key;data;_deps;prev;allow] ->
          Some (Ir_os.result (fun () ->
            (match allow with
             | Int z when Z.equal z Z.zero -> ()
             | _ -> raise (Ir_os.Lean_error (Ir_os.user_error "LeanOx: allowClosures is not supported")));
            let prev = match prev with
              | Int _ -> None
              | some -> match field_of some 0 with
                | Foreign f -> Some f
                | v -> fail "expected a compactor, found a %s" (kind v) in
            try Foreign (save ~path ~key data prev)
            with Failure msg -> raise (Ir_os.Lean_error (Ir_os.user_error msg))))
      | _ -> None)
  | "Lean.CompactedRegion.free" -> Some (fun _ -> function
      | [r] ->
          Some (Ir_os.result (fun () ->
            Mutex.protect lock (fun () -> Hashtbl.remove regions (path_of r)); unit))
      | _ -> None)
  | _ -> None
