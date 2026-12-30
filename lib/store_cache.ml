(* The store of a closure of .olean files, kept in a file between runs.
   Building a store decodes every module (Olean_store); the cache keeps
   what that builds, so a later run maps it instead: the term array and
   its [latest] straight into the start of their reservations, the other
   tables read in, and each theorem's proof as a block that a worker
   relocates into its arena, rewriting ids, where it would otherwise
   decode the proof from its file. It is the same Store.t either way.

   A file belongs to one root and search path, and to the exact files it
   was built from: every part of the closure by device, inode, size,
   modification and change time, and each module still found where it
   was. When a few have changed, the rest is used and those are decoded
   on top (Store_update). When much has, or another LeanOx executable
   wrote it, or its own checks fail (lengths, bounds, a hash of every
   byte), it is built again. It is trusted as the .olean files are:
   whoever can write it can make LeanOx accept anything (ARCHITECTURE.md).

   The file: a prologue (magic, format, the writer's identity, where the
   header and body are and their hashes), then the body, whose sections
   start at multiples of [align]: the terms, their [latest], the proof
   blocks, the other tables (Marshal); then the header (Marshal: root,
   search path, modules, file stamps, where the sections are). *)
module S = Store
open Cache_io

let format = 9
let align = 65536
let magic = "LEANOXC1"
let prologue = 128

(* The build that writes and reads: this format and the executable. *)
let identity = lazy (Cache_io.identity format)

type header = {
  root : string;
  dirs : string list;
  files : Store_update.files;
  nodes_at : int; latest_at : int; blocks_at : int; meta_at : int; meta_len : int;
}

(* Everything of the store but its term arrays and the tables derived
   cheaply (operations, which are closures, and the known constants). *)
type meta = {
  edition : Edition.t;
  terms : int;
  levels : int array; lists : int array array; nats : Z.t array; strs : string array;
  params : string array; decls : S.decl array; order : int array;
  ids : (string,int) Hashtbl.t; files : string array; home : int array; spans : (int * int) array; proofs : S.proof array;
  cases : S.cases option array; matchers : S.matcher option array;
  shapes : S.shape option array;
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
  let own = Filename.basename file in
  let stem = String.sub own 0 (String.length own - 32 - String.length ".store") in
  Cache_io.sweep ~keep:0 file ~same:(fun f ->
    String.length f = String.length own
    && String.starts_with ~prefix:stem f && Filename.check_suffix f ".store")

let up x = (x + align - 1) / align * align

let write ~jobs fd (store : S.t) (h : header) =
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
      { edition = store.edition; terms; levels = store.levels; lists = store.lists; nats = store.nats; strs = store.strs;
        params = store.params; decls = store.decls; order = store.order; ids = store.ids;
        files = store.files; home = store.home; spans = store.spans;
        cases = store.cases; matchers = store.matchers; shapes = store.shapes;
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
  write_all fd p 0

(* What a load records of the closure, as soon as its files are open. *)
let describe root dirs (graph : Olean.graph) =
  { root; dirs; files = Store_update.survey graph;
    nodes_at = 0; latest_at = 0; blocks_at = 0; meta_at = 0; meta_len = 0 }

exception Invalid of string
let invalid fmt = Printf.ksprintf (fun s -> raise (Invalid s)) fmt

(* The store a valid cache file holds, else why not. With [update], one
   for files of which a few have changed since is brought up to date. *)
let open_ ?(update=false) ~jobs file root dirs =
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
    let state = Store_update.inspect ~jobs ~dirs h.files in
    let plan =
      if Store_update.unchanged state then None
      else if not update then invalid "a source changed"
      else match Store_update.make ~jobs ~dirs root state with
        | Some plan -> Some plan
        | None -> invalid "too much has changed" in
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
       || Array.length m.home <> Array.length m.decls
       || Array.length m.files <> Array.length h.files.sources || Array.length m.spans <> Array.length m.files
       || Array.exists (fun (first,stop) -> first < 0 || stop < first || stop > terms) m.spans
       || Array.exists (fun f -> f < 0 || f >= Array.length m.files) m.home
       || Array.length m.matchers <> Array.length m.decls
       || Array.length m.shapes <> Array.length m.decls || Array.length m.order > Array.length m.decls
       || Array.length m.levels mod 3 <> 0 then invalid "malformed sections";
    Proof_block.validate ~bytes:(h.meta_at - h.blocks_at) ~files:(Array.length m.files)
      m.blocks m.proofs m.decls;
    let nodes = Ints.reserve (S.width * S.max_terms) and latest = Ints.reserve S.max_terms in
    if not (map_into nodes fd h.nodes_at (4 * S.width * terms) && map_into latest fd h.latest_at (4 * terms))
    then (Ints.unreserve nodes; Ints.unreserve latest; invalid "cannot be mapped");
    phase "map";
    let constant s = Option.value ~default:(-1) (Hashtbl.find_opt m.ids s) in
    let store =
      { S.edition = m.edition; nodes; terms; latest; levels = m.levels; lists = m.lists; nats = m.nats; strs = m.strs;
        params = m.params; decls = m.decls; order = m.order; ids = m.ids;
        files = m.files; home = m.home; spans = m.spans; ops = S.operations m.edition m.decls;
        cases = m.cases; matchers = m.matchers; shapes = m.shapes; known = S.known constant;
        proofs = m.proofs; chunks = S.chunks terms;
        decode = (fun _ _ _ -> assert false); checked = ignore } in
    let store = { store with decode = Proof_block.reader fd ~at:h.blocks_at m.blocks store } in
    phase "derive";
    (* The descriptor stays open: workers read the blocks through it. *)
    match plan with
    | None -> Ok store
    | Some plan ->
        match Store_update.apply ~jobs ~dirs store plan with
        | Some (store,modules) ->
            phase "update";
            if Sys.getenv_opt "LEANOX_STATS" <> None then
              Printf.eprintf "  store cache: %d modules decoded again\n" modules;
            Ok store
        | None ->
            Ints.unreserve nodes; Ints.unreserve latest;
            invalid "the changes reach too far"
  with
  | Invalid why -> close (); Error why
  | Unix.Unix_error (e,_,_) -> close (); Error (Unix.error_message e)
  | Failure why | Invalid_argument why | Sys_error why -> close (); Error why
  | End_of_file -> close (); Error "truncated"

(* Decode the files again, with proofs as relocatable blocks, write them
   and map the result. The comparison tool uses both stores. *)
let rebuild ~jobs file root dirs =
  let output = Cache_io.create file in
  let header = ref None in
  let opened g = header := Some (try Ok (describe root dirs g) with e -> Error e) in
  let store,release =
    match Olean_store.load ~jobs ~dirs ~proofs:Independent_blocks ~opened root with
    | exception e -> discard output; raise e
    | loaded -> loaded in
  let phase = Olean_store.phases () in
  let write_cache fd = match !header with
    | Some (Ok h) -> write ~jobs fd store h
    | Some (Error e) -> raise e
    | None -> failwith "missing store cache header" in
  let mapped = match publish output write_cache with
    | Error e -> Error ("not written: " ^ Printexc.to_string e)
    | Ok () ->
        evict file;
        phase "write";
        Result.map_error (fun why -> "just written is " ^ why) (open_ ~jobs file root dirs) in
  store,release,mapped

let locate includes path =
  let root = Unix.realpath path in
  root,Olean.search_path root includes

(* The store of the closure of [path], and whether its cache is worth
   writing: a miss decodes the files directly, so a first check waits
   for nothing but the check. *)
let load ~jobs ?(includes=[]) path =
  let root,dirs = locate includes path in
  let direct () = fst (Olean_store.load ~jobs ~dirs root) in
  let stats = Sys.getenv_opt "LEANOX_STATS" <> None in
  match directory () with
  | None -> direct (),false
  | Some dir ->
      let file = Filename.concat dir (file_name root dirs) in
      match open_ ~update:true ~jobs file root dirs with
      | Ok store -> if stats then Printf.eprintf "  store cache %s\n" file; store,false
      | Error why ->
          if stats then Printf.eprintf "  store cache: %s\n" why;
          direct (),true

(* Make the cache of [path] valid. Returns what was done. *)
let refresh ~wait ~jobs ~includes path =
  match directory () with
  | None -> failwith "LEANOX_CACHE is off"
  | Some dir ->
      let root,dirs = locate includes path in
      let file = Filename.concat dir (file_name root dirs) in
      let update () = match open_ ~jobs file root dirs with
        | Ok _ -> "is current: " ^ file
        | Error _ ->
            match rebuild ~jobs file root dirs with
            | _,_,Ok _ -> "written: " ^ file
            | _,_,Error why -> failwith (Printf.sprintf "store cache %s %s" file why) in
      Option.value ~default:"is being written by another process"
        (Cache_io.exclusively ~wait dir update)

(* [refresh] in a process of its own that outlives this one. ARGS is the
   command line that asks for it. *)
let refresh_later args =
  Option.iter (fun dir ->
    match Cache_io.detach dir args with
    | () -> prerr_endline "writing the cache in the background for the next check"
    | exception (Unix.Unix_error _ as e) ->
        Printf.eprintf "leanox: store cache not written: %s\n%!" (Printexc.to_string e)) (directory ())
