(* Linkable Lean IR. Keep each module image and its name table once.
   Most declarations in a linked library never need their bodies. *)
open Compact
include Ir_decl

type origin = { owner : string; lock : Mutex.t; read : int -> decl }
type entry = {
  id : string;
  origin : origin;
  address : int;
  mutable cached : decl or_null [@atomic];
}
type t = {
  path : string;
  module_name : string;
  package : string option;
  decls : entry iarray;
  exports : (string * string) list;
  imports : string list;
  inits : (string * string option) list;
}

(* A package contributes exactly one component to the demangled stem.
   Never drop arbitrary prefixes. Even Init can be an unrelated suffix. *)
let initializer_module modules parts =
  let lookup package path =
    let name = String.concat "." path in
    match Hashtbl.find_opt modules name with
    | Some md when md.package = package -> Some name
    | _ -> None in
  match lookup None parts, parts with
  | None, pkg :: (_ :: _ as path) -> lookup (Some pkg) path
  | result, _ -> result

(* Mark before descending so a diamond or a reentrant plugin load
   cannot repeat an action. Startup and static analysis use the same
   import order and the same interpretation of both init attributes. *)
let iter_initializers ~modules ~started root f =
  let rec start name =
    if not (Hashtbl.mem started name) then begin
      Hashtbl.add started name ();
      Option.iter (fun md ->
        List.iter start md.imports;
        List.iter (fun (decl,init) ->
          f ~decl ~action:(Option.value init ~default:decl) ~stores:(Option.is_some init))
          md.inits) (Hashtbl.find_opt modules name)
    end in
  start root

module Compacted = Decls (Olean_decode.Objects)

(* Entries from one image share a name table and its lock. Publish a
   declaration only after decoding succeeds. Readers of an already
   decoded entry need neither a lock nor a second name lookup. *)
let index owner image name entries =
  let origin = {owner; lock=Mutex.create (); read=Compacted.decl image name} in
  Iarray.map (fun address ->
    let id = name (field (locate image address) 0) in
    {id;origin;address;cached=Null}) (array image entries)

let id e = e.id
let owner e = e.origin.owner
let address e = e.address

let decode e = match e.cached with
  | This d -> d
  | Null ->
      Mutex.protect e.origin.lock (fun () ->
        match e.cached with
        | This d -> d
        | Null ->
            let d = e.origin.read e.address in
            e.cached <- This d;
            d)

let decoded m = Iarray.map decode m.decls

(* Both attributes store pairs of names in declaration order. *)
let attributes ~public image name entries =
  let exports = ref [] and inits = ref [] in
  let pairs entry add =
    Iarray.iter (fun p ->
      let pair = ctor image p 2 in
      add (name (field pair 0)) (name (field pair 1)))
      (array image (field entry 1)) in
  Iarray.iter (fun p ->
    let entry = ctor image p 2 in
    match name (field entry 0) with
    | "Lean.exportAttr" when public ->
        pairs entry (fun decl symbol -> exports := (symbol,decl) :: !exports)
    | "Lean.builtinInitAttr" | "Lean.regularInitAttr" ->
        pairs entry (fun decl init ->
          let action = if init = "" then None else Some init in
          inits := (decl,action) :: !inits)
    | _ -> ()) entries;
  List.rev !exports,List.rev !inits

let public_attributes path =
  if not (Sys.file_exists path) then [],[] else
  let image,root = open_module ~view:`Public path in
  let name,entries = Olean_decode.extensions image root in
  attributes ~public:true image name entries

(* Preserve a deterministic order when a specialization occurs in
   more than one companion. The linker keeps its first occurrence. *)
let companions dirs =
  let rec collect acc dir =
    Array.fold_left (fun acc entry ->
      let path = Filename.concat dir entry in
      if Sys.is_directory path then collect acc path
      else if Filename.check_suffix entry ".ir" then path :: acc else acc)
      acc (Sys.readdir dir) in
  List.sort String.compare (List.fold_left collect [] dirs)

(* Use the same directory prefix for matching and slicing, including
   when -I was given a trailing separator. *)
let module_name dirs path =
  let path = Filename.remove_extension path in
  let relative dir =
    let prefix = Filename.concat dir "" in
    if not (String.starts_with ~prefix path) then None else
    let start = String.length prefix in
    let rel = String.sub path start (String.length path - start) in
    Some (String.concat "." (String.split_on_char '/' rel)) in
  Option.value ~default:path (List.find_map relative dirs)

(* A non-module file carries its code and attributes in the same
   public image. A modular .olean cannot replace a missing companion. *)
let load ?(dirs=[]) path =
  try
    let embedded = Filename.check_suffix path ".olean" in
    let image,root =
      if embedded then open_module ~view:`Public path
      else if Filename.check_suffix path ".ir" then open_ir path
      else fail "expected an .ir or .olean file" in
    if embedded && bool root 0 then fail "missing IR companion for modular file";
    let module_name = module_name dirs path in
    let src = Olean_decode.read_root path image root in
    let name = Olean_decode.name src.names in
    let entries = array image src.entries in
    let found = ref [] and package = ref None in
    Iarray.iter (fun p ->
      let entry = ctor image p 2 in
      match name (field entry 0) with
      | "Lean.IR.declMapExt" ->
          found := index module_name image name (field entry 1) :: !found
      | "_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt" ->
          (match array image (field entry 1) with
           (* Option PkgId: some carries tag 1. *)
           | [:p:] when p <> 1 ->
               let o = locate image p in
               check o 1 1;
               package := Some (string image (field o 0))
           | _ -> ())
      | _ -> ()) entries;
    let decls = match !found with
      | [] -> [::]
      | [ds] -> ds
      | _ -> fail "repeated Lean.IR.declMapExt entry" in
    let exports,inits =
      if embedded then attributes ~public:true image name entries else
      (* Lean keeps [init] entries in the .ir too. The lists may overlap. *)
      let exports,inits = public_attributes (Filename.remove_extension path ^ ".olean") in
      let _,extra = attributes ~public:false image name entries in
      exports,inits @ List.filter (fun e -> not (List.mem e inits)) extra in
    {path;module_name;package= !package;decls;exports;inits;imports=src.imports},src.header
  with Failure msg -> fail "%s: %s" path msg

(* A directory can contain independent executables that all define
   main. Resolve only the requested programs and their imports. *)
let closure ~jobs ~dirs roots =
  let resolve name = match Module_files.locate ~fallback:".olean" dirs name ".ir" with
    | Some path -> path
    | None -> fail "missing IR module %s (set -I DIR)" name in
  let modules,_,_ = Module_files.discover ~jobs ~kind:"IR"
    ~read:(fun path -> fst (load ~dirs path)) ~imports:(fun m -> m.imports)
    ~resolve (List.map resolve roots) in
  modules

(* A module as the link cache (Ir_link) recorded it: its index without
   its image, which is mapped when one of its declarations is first
   decoded, under the module's lock, as [index] would have read it. *)
let of_index ~path ~module_name ~package ~imports ~exports ~inits ids addresses =
  let reader = lazy (
    let image,root = open_ir path in
    let src = Olean_decode.read_root path image root in
    Compacted.decl image (Olean_decode.name src.names)) in
  let origin = {owner=module_name; lock=Mutex.create (); read=(fun a -> Lazy.force reader a)} in
  let decls = Iarray.init (Array.length ids) (fun i ->
    {id=ids.(i); origin; address=addresses.(i); cached=Null}) in
  {path;module_name;package;decls;exports;imports;inits}

(* Names and sizes of the extension entries in one module part. *)
let entries path =
  let image,root =
    if Filename.check_suffix path ".ir" then open_ir path
    else if Filename.check_suffix path ".olean.server" then
      open_module ~view:`Server (Filename.chop_suffix path ".server")
    else if Filename.check_suffix path ".olean.private" then
      open_module ~view:`Private (Filename.chop_suffix path ".private")
    else open_module ~view:`Public path in
  let name,entries = Olean_decode.extensions image root in
  Iarray.to_list (Iarray.map (fun p ->
    let entry = ctor image p 2 in
    name (field entry 0),Iarray.length (array image (field entry 1))) entries)
