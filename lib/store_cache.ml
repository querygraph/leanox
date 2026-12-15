(* The store of a closure of .olean files, kept in a file between runs.
   Building a store decodes every module (Olean_store); the cache keeps
   what that builds, so a later run maps it instead: the term array and
   its [latest] straight into the start of their reservations, the other
   tables read in, and each theorem's proof as a block that a worker
   relocates into its arena, rewriting ids, where it would otherwise
   decode the proof from its file. It is the same Store.t either way.

   A file belongs to one root and search path, and is valid only for the
   exact files it was built from: every part of the closure by device,
   inode, size, modification and change time, each module still found
   where it was, and the LeanOx executable that wrote it. Anything else,
   or a file whose own checks fail (lengths, bounds, a hash of every
   byte), and it is built again. It is trusted as the .olean files are:
   whoever can write it can make LeanOx accept anything (ARCHITECTURE.md).

   The file: a prologue (magic, format, the writer's identity, where the
   header and body are and their hashes), then the body, whose sections
   start at multiples of [align]: the terms, their [latest], the proof
   blocks, the other tables (Marshal); then the header (Marshal: root,
   search path, modules, file stamps, where the sections are). *)
module S = Store
open Cache_io

let format = 2
let align = 65536
let magic = "LEANOXC1"
let prologue = 128

(* $LEANOX_CACHE, else the user's cache directory; LEANOX_CACHE=off for none. *)
let directory () =
  match Sys.getenv_opt "LEANOX_CACHE" with
  | Some "off" -> None
  | Some d when d <> "" -> Some d
  | _ ->
      let home = Sys.getenv_opt "HOME" in
      match Sys.getenv_opt "XDG_CACHE_HOME",home with
      | Some d,_ when d <> "" -> Some (Filename.concat d "leanox")
      | _,Some h when h <> "" ->
          let mac = Filename.concat h "Library/Caches" in
          Some (Filename.concat (if Sys.file_exists mac then mac else Filename.concat h ".cache") "leanox")
      | _ -> None

(* A file as it is now; any write to it changes its change time. *)
type stamp = { dev : int; ino : int; size : int; mtime : int64; ctime : int64 }
let stamp path =
  let s = Unix.stat path in
  { dev = s.st_dev; ino = s.st_ino; size = s.st_size;
    mtime = Int64.bits_of_float s.st_mtime; ctime = Int64.bits_of_float s.st_ctime }

(* The build that writes and reads: the format and the executable. *)
let identity = lazy (
  let exe = try Unix.realpath Sys.executable_name with _ -> Sys.executable_name in
  Digest.string (Marshal.to_string (format,exe,stamp exe,Sys.big_endian,Sys.word_size) []))

type header = {
  root : string;
  dirs : string list;
  modules : (string * string) array;     (* every import, by name, and the file it resolved to *)
  files : (string * stamp) array;        (* every part of the closure *)
  nodes_at : int; latest_at : int; blocks_at : int; meta_at : int; meta_len : int;
}

(* Everything of the store but its term arrays and the tables derived
   cheaply (operations, which are closures, and the known constants). *)
type meta = {
  terms : int;
  levels : int array; lists : int array array; nats : Z.t array; strs : string array;
  params : string array; decls : S.decl array; order : int array;
  ids : (string,int) Hashtbl.t; proofs : S.proof array;
  cases : S.cases option array; matchers : S.matcher option array;
  blocks : Proof_block.index;
}

let file_name root dirs =
  let base = Filename.remove_extension (Filename.basename root) in
  Printf.sprintf "%s-%s.store" base (Digest.to_hex (Digest.string (String.concat "\000" (root :: dirs))))

(* One cache a root name: writing one removes the others of that name
   (made for other search paths, or for a file of the same name
   elsewhere), so the directory grows with the roots checked, not with
   every way of reaching them. A reader that has one of them mapped
   keeps it until it is done. *)
let evict file =
  let dir = Filename.dirname file and own = Filename.basename file in
  let stem = String.sub own 0 (String.length own - 32 - String.length ".store") in
  let others = try Sys.readdir dir with Sys_error _ -> [||] in
  Array.iter (fun f ->
    if f <> own && String.length f = String.length own
       && String.starts_with ~prefix:stem f && Filename.check_suffix f ".store"
    then try Sys.remove (Filename.concat dir f) with Sys_error _ -> ()) others

let up x = (x + align - 1) / align * align

(* Write the cache of [store] to [file], through a temporary file. *)
let write ~jobs file (store : S.t) (h : header) =
  let dir = Filename.dirname file in
  let rec mkdirs d =
    if not (Sys.file_exists d) then begin
      mkdirs (Filename.dirname d);
      try Unix.mkdir d 0o755 with Unix.Unix_error (Unix.EEXIST,_,_) -> ()
    end in
  mkdirs dir;
  let tmp = Printf.sprintf "%s.%d.%d.tmp" file (Unix.getpid ()) (Random.State.bits (Random.State.make_self_init ())) in
  let fd = Unix.openfile tmp [O_RDWR; O_CREAT; O_EXCL; O_CLOEXEC] 0o644 in
  match
    let terms = store.terms in
    let nodes_at = align in
    let latest_at = up (nodes_at + 4 * S.width * terms) in
    let blocks_at = up (latest_at + 4 * terms) in
    pwrite fd store.nodes 0 (4 * S.width * terms) nodes_at;
    pwrite fd store.latest 0 (4 * terms) latest_at;
    (* Pad the latest section: the mappings take whole pages. *)
    if blocks_at > latest_at + 4 * terms then write_all fd (Bytes.make 1 '\000') (blocks_at - 1);
    let blocks,stop = Proof_block.write ~jobs fd ~at:blocks_at store in
    let meta_at = up stop in
    let meta = Marshal.to_bytes
        { terms; levels = store.levels; lists = store.lists; nats = store.nats; strs = store.strs;
          params = store.params; decls = store.decls; order = store.order; ids = store.ids;
          cases = store.cases; matchers = store.matchers;
          proofs = Array.mapi (fun p (pr : S.proof) -> { pr with root = p }) store.proofs; blocks } [] in
    write_all fd meta meta_at;
    let header_at = meta_at + Bytes.length meta in
    let header = Marshal.to_bytes { h with nodes_at; latest_at; blocks_at; meta_at; meta_len = Bytes.length meta } [] in
    write_all fd header header_at;
    let file_len = header_at + Bytes.length header in
    let p = Bytes.make prologue '\000' in
    Bytes.blit_string magic 0 p 0 8;
    let set i x = Bytes.set_int64_le p (8 + 8*i) (Int64.of_int x) in
    set 0 format; set 1 header_at; set 2 (Bytes.length header); set 3 (hash ~jobs fd header_at (Bytes.length header));
    set 4 align; set 5 (header_at - align); set 6 (hash ~jobs fd align (header_at - align)); set 7 file_len;
    Bytes.blit_string (Lazy.force identity) 0 p 72 16;
    write_all fd p 0;
    Unix.close fd;
    Unix.rename tmp file;
    evict file
  with
  | () -> ()
  | exception e -> (try Unix.close fd with _ -> ()); (try Unix.unlink tmp with _ -> ()); raise e

(* What a load records of the closure, as soon as its files are open. *)
let describe root dirs (graph : Olean.graph) =
  let modules = Hashtbl.fold (fun name path acc -> (name,path) :: acc) graph.modules [] in
  { root; dirs; modules = Array.of_list (List.sort compare modules);
    files = Array.of_list (List.map (fun (path,_) -> path,stamp path) (Olean.parts graph));
    nodes_at = 0; latest_at = 0; blocks_at = 0; meta_at = 0; meta_len = 0 }

exception Invalid of string
let invalid fmt = Printf.ksprintf (fun s -> raise (Invalid s)) fmt

(* The store a valid cache file holds, else why not. *)
let open_ ~jobs file root dirs =
  let phase = Olean_store.phases () in
  match Unix.openfile file [O_RDONLY; O_CLOEXEC] 0 with
  | exception Unix.Unix_error (e,_,_) -> Error (Unix.error_message e)
  | fd ->
  let close () = Unix.close fd in
  try
    let size = (Unix.fstat fd).st_size in
    if size < prologue then invalid "truncated";
    let p = read_all fd 0 prologue in
    let get i = Int64.to_int (Bytes.get_int64_le p (8 + 8*i)) in
    if Bytes.sub_string p 0 8 <> magic || get 0 <> format then invalid "another format";
    if Bytes.sub_string p 72 16 <> Lazy.force identity then invalid "written by another build";
    let header_at = get 1 and header_len = get 2 and body_at = get 4 and body_len = get 5 in
    if get 7 <> size || header_at < 0 || header_len <= 0 || header_at + header_len <> size
       || body_at <> align || body_len <> header_at - align then invalid "truncated or malformed";
    let header = read_all fd header_at header_len in
    if hash ~jobs fd header_at header_len <> get 3 then invalid "corrupt header";
    let h : header = Marshal.from_bytes header 0 in
    if h.root <> root || h.dirs <> dirs then invalid "another root";
    (* The sources: each file as it was, each import found where it was. *)
    let stale = Parallel.init ~jobs ~grain:64 (Array.length h.files) (fun i ->
      let path,st = h.files.(i) in
      match stamp path with s -> s <> st | exception _ -> true) in
    if Iarray.exists Fun.id stale then invalid "a source changed";
    let moved = Parallel.init ~jobs ~grain:64 (Array.length h.modules) (fun i ->
      let name,path = h.modules.(i) in
      match Olean.locate_module dirs name with Some q -> q <> path | None | exception _ -> true) in
    if Iarray.exists Fun.id moved then invalid "an import moved";
    phase "validate";
    if hash ~jobs fd body_at body_len <> get 6 then invalid "corrupt";
    phase "hash";
    let in_body at len = at >= body_at && len >= 0 && at + len <= header_at in
    if not (in_body h.meta_at h.meta_len) then invalid "malformed tables";
    let mb = read_all fd h.meta_at h.meta_len in
    let m : meta = Marshal.from_bytes mb 0 in
    phase "tables";
    let terms = m.terms in
    if terms < 0 || terms > S.max_terms || h.nodes_at mod align <> 0 || h.latest_at mod align <> 0
       || not (in_body h.nodes_at (up (4 * S.width * terms)))
       || not (in_body h.latest_at (up (4 * terms)))
       || not (in_body h.blocks_at (h.meta_at - h.blocks_at))
       || Array.length m.cases <> Array.length m.decls
       || Array.length m.matchers <> Array.length m.decls || Array.length m.order > Array.length m.decls
       || Array.length m.levels mod 3 <> 0 then invalid "malformed sections";
    Proof_block.validate ~bytes:(h.meta_at - h.blocks_at) ~files:(Array.length h.files)
      m.blocks m.proofs m.decls;
    let nodes = Ints.reserve (S.width * S.max_terms) and latest = Ints.reserve S.max_terms in
    if not (map_into nodes fd h.nodes_at (4 * S.width * terms) && map_into latest fd h.latest_at (4 * terms))
    then (Ints.unreserve nodes; Ints.unreserve latest; invalid "cannot be mapped");
    phase "map";
    let constant s = Option.value ~default:(-1) (Hashtbl.find_opt m.ids s) in
    let store =
      { S.nodes; terms; latest; levels = m.levels; lists = m.lists; nats = m.nats; strs = m.strs;
        params = m.params; decls = m.decls; order = m.order; ids = m.ids; ops = S.operations m.decls;
        cases = m.cases; matchers = m.matchers; known = S.known constant;
        proofs = m.proofs; chunks = S.chunks terms;
        decode = Proof_block.read fd ~at:h.blocks_at m.blocks; checked = ignore } in
    phase "derive";
    (* The descriptor stays open: workers read the blocks through it. *)
    Ok store
  with
  | Invalid why -> close (); Error why
  | Unix.Unix_error (e,_,_) -> close (); Error (Unix.error_message e)
  | Failure why | Invalid_argument why -> close (); Error why
  | End_of_file -> close (); Error "truncated"

(* Build the store from the files and write its cache to [file]: the
   original store, its release function and either the mapped store or
   the reason the cache could not be used. *)
let rebuild ~jobs file root dirs =
  let header = ref None in
  let store,release = Olean_store.load ~jobs ~dirs ~proofs:Independent_blocks root
      ~opened:(fun g -> header := Some (try Ok (describe root dirs g) with e -> Error e)) in
  let phase = Olean_store.phases () in
  let write_cache () =
    match !header with
    | Some (Ok h) -> write ~jobs file store h
    | Some (Error e) -> raise e
    | None -> failwith "missing store cache header" in
  match write_cache () with
  | exception e -> store,release,Error ("not written: " ^ Printexc.to_string e)
  | () ->
      phase "write";
      store,release,(match open_ ~jobs file root dirs with Ok c -> Ok c | Error why -> Error ("just written is " ^ why))

(* The store of the closure of [path]: from its cache when valid, else
   built from the files, then written to the cache and mapped from it. *)
let load ~jobs ?(includes=[]) path =
  let root = Unix.realpath path in
  let dirs = Olean.search_path root includes in
  let stats = Sys.getenv_opt "LEANOX_STATS" <> None in
  match directory () with
  | None -> fst (Olean_store.load ~jobs ~dirs root)
  | Some dir ->
      let file = Filename.concat dir (file_name root dirs) in
      match open_ ~jobs file root dirs with
      | Ok store -> if stats then Printf.eprintf "  store cache %s\n" file; store
      | Error why ->
          if stats then Printf.eprintf "  store cache: %s\n" why;
          match rebuild ~jobs file root dirs with
          | _,release,Ok cached -> release (); cached
          | store,_,Error why -> Printf.eprintf "leanox: store cache %s %s\n%!" file why; store
