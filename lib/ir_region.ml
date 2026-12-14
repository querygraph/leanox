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
  | "Lean.CompactedRegion.free" -> Some (fun _ -> function
      | [r] ->
          Some (Ir_os.result (fun () ->
            Mutex.protect lock (fun () -> Hashtbl.remove regions (path_of r)); unit))
      | _ -> None)
  | _ -> None
