(* Compacted regions: Lean's CompactedRegion.read.

   Lean maps an .olean part and uses its objects in place. So does
   LeanOx: a part is mapped read-only once (Compact.part) and its root is
   a compacted value (Ir_value.Region), read where it lies and decoded only
   as far as a runtime function looks. The bytes never change, so every
   domain shares one copy without locks. A .server or .private part
   points into the parts loaded before it, its dependencies. *)
open Ir_value

(* Each read owns one reference until free. Concurrent importers can
   release the same path independently while others load its dependents.
   Only lookup and publication need the lock. Packed values themselves
   retain the immutable mapping and its dependencies. *)
type entry = { loaded : region * value; mutable readers : int }
let regions : (string,entry) Hashtbl.t = Hashtbl.create 64
(* Regions translated to frozen images, by path: kept for the process,
   since images are never freed. *)
let images : (string,int) Hashtbl.t = Hashtbl.create 64
let lock = Mutex.create ()

let acquire path =
  match Hashtbl.find_opt regions path with
  | None -> None
  | Some e -> e.readers <- e.readers + 1; Some e.loaded

let release path = Mutex.protect lock (fun () ->
  match Hashtbl.find_opt regions path with
  | None -> ()
  | Some e ->
      e.readers <- e.readers - 1;
      if e.readers = 0 then Hashtbl.remove regions path)

let read path deps =
  match Mutex.protect lock (fun () -> acquire path) with
  | Some loaded -> loaded
  | None ->
      let part = Compact.target_part path in
      Mutex.protect lock (fun () ->
        match acquire path with
        | Some loaded -> loaded
        | None ->
            let dependency d = match Hashtbl.find_opt regions d with
              | Some e -> fst e.loaded
              | None -> fail "%s: dependency region %s is not loaded" path d in
            let region = Region.create part (List.map dependency deps) in
            let image = if not Ir_image.enabled then None else
              match List.map (Hashtbl.find_opt images) deps with
              | ks when List.for_all Option.is_some ks -> Ir_image.translate region (List.map Option.get ks)
              | _ -> None in
            Option.iter (Hashtbl.replace images path) image;
            let root = match image with
              | Some k -> Ir_image.root k region
              | None -> Region.pointer region (Int64.of_int part.root) in
            let loaded = region,root in
            Hashtbl.add regions path {loaded;readers=1};
            loaded)

(* CompactedRegion: its path and root, then the usize fields size,
   baseAddr and bufferOffset, then isMemoryMapped. *)
let region_value path (r:region) root =
  let s = Bytes.make 25 '\000' in
  Bytes.set_int64_le s 0 (Int64.of_int (Compact.size r.part.data));
  Bytes.set_int64_le s 8 (Int64.of_int r.part.base);
  with_scalars 0 [|of_string path;root|] s

(* Saving: Lean's CompactedRegion.save writes the object graph of a
   value as a compacted region mapped at an address derived from the key,
   so that it loads in place. The graph is walked once, sharing by
   identity (Compact_write also shares equal constructors and strings).
   Values read from a region are copied like the rest. A Compactor
   remembers what earlier parts wrote, so later parts of one module point
   into them, and where the next part goes. *)
type foreign += Compactor of { written : int64 Addresses.t; mutable next : int64 }

let save ~path ~key data prev =
  let written,base = match prev with
    | Some (Compactor c) -> c.written,c.next
    | Some _ -> fail "expected a compactor"
    | None ->
        (* Lean_hash.base: the key's hash, below 0x7f0000000000, 64 KiB aligned. *)
        let hash = if is_ctor key then box64 (u64_of key 0) else 1723L in
        Addresses.create 4096,Int64.logand (Int64.unsigned_rem hash 0x7f0000000000L) (-65536L) in
  let h = Compact_write.create ~origin:(Compact_write.origin base) () in
  let scalar_ctor tag b = Compact_write.ctor h tag [] ~extra:b in
  let rec write v = match classify v with
    | Number z -> Compact_write.nat h z
    | _ ->
        let k = address v in
        match Addresses.find_opt written k with
        | Some p -> p
        | None ->
            let p = object_ v in
            Addresses.replace written k p; p
  and object_ v = match classify v with
    | Constructor -> ctor v
    | String s -> Compact_write.string h s
    | Floating f -> let b = Bytes.create 8 in Bytes.set_int64_le b 0 (Int64.bits_of_float f);
        scalar_ctor 0 (Bytes.to_string b)
    | Elements a -> Compact_write.array h (List.map write (Array.to_list (Varray.to_array a)))
    | Byte_array s ->
        let n = String.length s in
        let addr = Compact_write.header h 1 1 248 in
        Compact_write.raw h (Int64.of_int n); Compact_write.raw h (Int64.of_int n);
        Buffer.add_string h.data s; Compact_write.pad h n;
        addr
    | Suspension ->
        let value = write (force (view v)) in
        let addr = Compact_write.header h 24 0 251 in
        Compact_write.field h value; Compact_write.raw h 0L;
        addr
    | Bignum z -> Compact_write.bignum h z
    | Number _ -> assert false
    | Function _ -> fail "CompactedRegion.save: closures are not supported (allowClosures)"
    | Reference | Opaque _ -> fail "CompactedRegion.save: cannot compact a %s" (kind v)
  and ctor v =
    let n = nfields v in
    let fields = List.init n (fun i -> write (field_of v i)) in
    let b,start,len = scalars_of v in
    Compact_write.ctor h (tag v) fields ~extra:(Bytes.sub_string b start len) in
  let root = write data in
  let next = Out_channel.with_open_bin path (fun oc ->
    Compact_write.output oc ~base ~root ~stop:(Compact_write.position h) (fun () ->
      Buffer.output_buffer oc h.data)) in
  Compactor {written;next}

let path_of v = to_string (field_of v 0)

let resolve name : (context -> value list -> value option) option =
  match name with
  | "Lean.CompactedRegion.read" -> Some (fun _ -> function
      | [path;deps] ->
          let path = to_string path in
          Some (Ir_os.result (fun () ->
            let deps = List.map path_of (Array.to_list (to_array deps)) in
            let r,root = try read path deps
              with Failure msg -> raise (Ir_os.Lean_error (Ir_os.user_error msg)) in
            obj 0 [|root;region_value path r root|]))
      | _ -> None)
  | "Lean.CompactedRegion.save" -> Some (fun _ -> function
      | [path;key;data;_deps;prev;allow] ->
          let path = to_string path in
          Some (Ir_os.result (fun () ->
            if not (is_num allow && not (to_bool allow)) then
              raise (Ir_os.Lean_error (Ir_os.user_error "LeanOx: allowClosures is not supported"));
            let prev = Option.map to_foreign (to_option prev) in
            try of_foreign (save ~path ~key data prev)
            with Failure msg -> raise (Ir_os.Lean_error (Ir_os.user_error msg))))
      | _ -> None)
  | "Lean.CompactedRegion.free" -> Some (fun _ -> function
      | [r] ->
          Some (Ir_os.result (fun () ->
            release (path_of r); unit))
      | _ -> None)
  | _ -> None
