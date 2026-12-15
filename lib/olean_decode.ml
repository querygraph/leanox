(* Lean 4.36 .olean modules: reading a module's constants, and the
   shared decoder (Decode) over compacted objects addressed by pointer.
   Addresses are unique only within one module. *)
open Env
open Term
open Compact

(* Compacted objects, read by address. A Nat field may be a scalar using
   all 63 payload bits, so it is read before any pointer conversion. *)
module Objects = struct
  type ctx = image
  type ptr = int
  type nonrec obj = obj
  let key p = p
  let is_scalar p = p land 1 = 1
  let small p = p lsr 1
  let obj = locate
  let tag (o:obj) = o.tag
  let fields (o:obj) = o.fields
  let field = field
  let byte = byte
  let u32 = u32
  let string = string
  let array = array
  let nat img (o:obj) i =
    let bits = String.get_int64_le o.region.data (o.pos+8+8*i) in
    if Int64.logand bits 1L = 1L then Z.of_int64 (Int64.shift_right_logical bits 1)
    else bignum img (pointer o (8+8*i))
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
  try f () with
  | Failure s | Invalid_argument s -> fail "%s: %s" path s
  | Stack_overflow -> fail "%s: object nesting too deep" path

let imports_of names root =
  let image = names.ctx in
  Iarray.to_list (array image (field root 0)) |> List.map (fun p ->
    let o = ctor image p 1 in
    Module_header.{id=name names (field o 0); all=bool o 0; exported=bool o 1; meta=bool o 2})

let read_root path image root =
  let names = {ctx=image;table=Ids.create 256;on_name=(fun _ _ -> ())} in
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
  let result = read_root src.path [main] (ctor [main] main.root 5) in
  if result.header<>src.header || result.modular<>src.modular then
    fail "inconsistent module headers";
  result)

let header (src:source) ptr = header src.names.ctx ptr

let create src index count =
  decoder ~label:src.path src.names {(arena ~shared:true) with next=index;step=count}

(* The declaration of a module's constant. *)
let constant d key h = constant ~key d h
