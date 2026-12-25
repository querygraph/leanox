(* Lean 4.36 .olean modules: reading a module's constants, and the
   shared decoder (Decode) over compacted objects addressed by pointer.
   Addresses are unique only within one module. *)
open Env
open Term
open Compact

(* Compacted objects, read by address. *)
module Objects = struct
  type ctx = image
  type ptr = int
  type nonrec obj = obj
  (* Ids indexes by low bits. Fold the word address into the aligned
     byte address so all buckets are usable. XOR with a right shift is
     reversible from the high bits down, even for malformed pointers. *)
  let key p = p lxor (p lsr 3)
  let is_scalar p = p land 1 = 1
  let small p = p lsr 1
  let obj = locate
  let tag (o:obj) = o.tag
  let fields (o:obj) = o.fields
  let field = field
  let byte = byte
  let u32 = u32
  let string = string
  let bytes = bytes
  let features = features
  let array = array
  let nat = nat_field
  let describe p = Printf.sprintf "0x%x" p
end

include Decode.Make (Objects)

type source = {
  path : string;
  names : names;
  imports : string list;
  header : Module_header.import list;
  modular : bool;
  entries : int;
  constants : (string * int * bool) iarray;
}

let at path f =
  try Sys.with_async_exns f with
  | Failure s | Invalid_argument s -> fail "%s: %s" path s
  | Stack_overflow -> fail "%s: object nesting too deep" path

let imports_of names root =
  let image = names.ctx in
  Iarray.to_list (array image (field root 0)) |> List.map (fun p ->
    let o = ctor image p 1 in
    Module_header.{id=name names (field o 0); all=bool o 0; exported=bool o 1; meta=bool o 2})

let name_table image = {ctx=image;table=Ids.create 256;on_name=(fun _ _ -> ())}

(* Extension readers need only names referenced by the entries. Leave
   the constant table and imports to readers of the whole module. *)
let extensions image root =
  name (name_table image),array image (field root 4)

let read_root path image root =
  let names = name_table image in
  let header = imports_of names root in
  let imports = List.map (fun i -> i.Module_header.id) header in
  let keys = array image (field root 1) and values = array image (field root 2) in
  if Iarray.length keys <> Iarray.length values then fail "constant array length mismatch";
  let constants = Iarray.mapi (fun i p ->
    let key = name names p in
    key,Iarray.get values i,internal image p) keys in
  {path;names;imports;header;modular=bool root 0;constants;entries=field root 4}

let read path = at path (fun () ->
  let image,root = open_module path in
  read_root path image root)

let public src = at src.path (fun () ->
  let main = List.hd (List.rev src.names.ctx) in
  let result = read_root src.path [main] (Compact.module_root [main] main) in
  if result.header<>src.header || result.modular<>src.modular then
    fail "inconsistent module headers";
  result)

let header (src:source) ptr = header src.names.ctx ptr

let create src index count =
  decoder ~label:src.path src.names {(arena ~shared:true) with next=index;step=count}

(* The declaration of a module's constant. *)
let constant d key h = constant ~key d h
