(* The link of a closure of IR modules, kept in a file between runs.
   Linking the front end (the closure of Lean, 2,484 modules) maps three
   files a module and decodes every declaration's name: about 2 s and
   most of a runner's start-up. The cache keeps what that builds, each
   module's imports, attributes and declaration names with their
   addresses, so a later run reads one file and maps a module's .ir pair
   only when it first decodes one of its declarations.

   A file belongs to one set of roots and search path, and is valid only
   for the exact files it was built from: each module's .ir pair and the
   public .olean its attributes came from (or that one's absence), by
   device, inode, size, modification and change time; each module still
   resolving to the same file; and the LeanOx executable that wrote it
   (Cache_io.identity). The body is hashed and checked before it is
   unmarshalled. Otherwise, and for a closure with IR embedded in an
   .olean, the closure is linked from its files. It is trusted as the
   .ir files are. *)
open Cache_io

let format = 1
let magic = "LEANOXL1"
let identity = lazy (Cache_io.identity format)

type recorded = {
  path : string;
  module_name : string;
  package : string option;
  imports : string list;
  exports : (string * string) list;
  inits : (string * string option) list;
  ids : string array;
  addresses : int array;
}

type body = {
  roots : string list;
  dirs : string list;
  modules : recorded array;
  files : (string * stamp option) array;
}

let resolve dirs name = Module_files.locate ~fallback:".olean" dirs name ".ir"

(* The files a module was read from: its pair and its public .olean. *)
let sources (m : Ir.t) =
  [m.path; m.path ^ ".sig"; Filename.remove_extension m.path ^ ".olean"]

let stamp_opt path = if Sys.file_exists path then Some (stamp path) else None

(* One file per closure and build, so two builds used in turn (an A/B
   comparison, a checker beside a runner) do not each invalidate the
   other's; writing one keeps the most recent other build's and removes
   the rest, and the unnamed file of earlier versions. *)
let key roots dirs = "link-" ^ Digest.to_hex (Digest.string (String.concat "\000" (roots @ "" :: dirs)))
let file_name roots dirs =
  Printf.sprintf "%s-%s.ir-link" (key roots dirs) (Digest.to_hex (Lazy.force identity))

exception Invalid of string
let invalid why = raise (Invalid why)

let read ~jobs file roots dirs =
  match Unix.openfile file [O_RDONLY; O_CLOEXEC] 0 with
  | exception Unix.Unix_error (e,_,_) -> Error (Unix.error_message e)
  | fd ->
  Fun.protect ~finally:(fun () -> Unix.close fd) (fun () ->
  try
    let size = (Unix.fstat fd).st_size in
    if size < 40 then invalid "truncated";
    let p = read_all fd 0 40 in
    if Bytes.sub_string p 0 8 <> magic then invalid "another format";
    if Bytes.sub_string p 8 16 <> Lazy.force identity then invalid "written by another build";
    let len = Int64.to_int (Bytes.get_int64_le p 24) in
    if len <> size - 40 then invalid "truncated or malformed";
    if hash ~jobs fd 40 len <> Int64.to_int (Bytes.get_int64_le p 32) then invalid "corrupt";
    let b : body = Marshal.from_bytes (read_all fd 40 len) 0 in
    if b.roots <> roots || b.dirs <> dirs then invalid "another closure";
    let stale = Parallel.init ~jobs ~grain:64 (Array.length b.files) (fun i ->
      let path,st = b.files.(i) in
      match stamp_opt path with s -> s <> st | exception _ -> true) in
    if Iarray.exists Fun.id stale then invalid "a source changed";
    let moved = Parallel.init ~jobs ~grain:64 (Array.length b.modules) (fun i ->
      let m = b.modules.(i) in
      match resolve dirs m.module_name with Some q -> q <> m.path | None | exception _ -> true) in
    if Iarray.exists Fun.id moved then invalid "a module moved";
    Ok (Iarray.of_array (Array.map (fun r ->
      Ir.of_index ~path:r.path ~module_name:r.module_name ~package:r.package ~imports:r.imports
        ~exports:r.exports ~inits:r.inits r.ids r.addresses) b.modules))
  with
  | Invalid why -> Error why
  | Unix.Unix_error (e,_,_) -> Error (Unix.error_message e)
  | Failure why | Invalid_argument why -> Error why
  | End_of_file -> Error "truncated")

let write ~jobs file roots dirs (modules : Ir.t iarray) =
  let record (m : Ir.t) =
    { path = m.path; module_name = m.module_name; package = m.package; imports = m.imports;
      exports = m.exports; inits = m.inits;
      ids = Array.map Ir.id (Iarray.to_array m.decls);
      addresses = Array.map Ir.address (Iarray.to_array m.decls) } in
  let ms = Iarray.to_list modules in
  let files = List.concat_map sources ms |> List.map (fun f -> f,stamp_opt f) in
  let data = Marshal.to_bytes
      { roots; dirs; modules = Array.of_list (List.map record ms); files = Array.of_list files } [] in
  let out = create file in
  publish out (fun fd ->
    write_all fd data 40;
    let p = Bytes.make 40 '\000' in
    Bytes.blit_string magic 0 p 0 8;
    Bytes.blit_string (Lazy.force identity) 0 p 8 16;
    Bytes.set_int64_le p 24 (Int64.of_int (Bytes.length data));
    Bytes.set_int64_le p 32 (Int64.of_int (hash ~jobs fd 40 (Bytes.length data)));
    write_all fd p 0)

(* The closure of [roots], from the cache when it is valid; else linked
   from its files and, when every module has its own .ir pair, recorded. *)
let closure ~jobs ~dirs roots =
  match Cache_io.directory () with
  | None -> Ir.closure ~jobs ~dirs roots
  | Some dir ->
      let file = Filename.concat dir (file_name roots dirs) in
      match read ~jobs file roots dirs with
      | Ok modules -> modules
      | Error _ ->
          let modules = Ir.closure ~jobs ~dirs roots in
          if Iarray.for_all (fun (m : Ir.t) -> Filename.check_suffix m.path ".ir") modules then
            (match write ~jobs file roots dirs modules with
             | Ok () ->
                 let key = key roots dirs in
                 Cache_io.sweep ~keep:1 file ~same:(fun f ->
                   String.starts_with ~prefix:key f && Filename.check_suffix f ".ir-link")
             | Error _ | exception _ -> ());
          modules
