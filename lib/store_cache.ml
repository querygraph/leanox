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

let format = 1
let align = 65536
let magic = "LEANOXC1"
let prologue = 128

external pread : Unix.file_descr -> ('a,'b,Bigarray.c_layout) Bigarray.Array1.t -> int -> int -> int -> unit = "leanox_pread"
external pwrite : Unix.file_descr -> ('a,'b,Bigarray.c_layout) Bigarray.Array1.t -> int -> int -> int -> unit = "leanox_pwrite"
external hash_file : Unix.file_descr -> int -> int -> int = "leanox_hash_file"
external map_into : Ints.t -> Unix.file_descr -> int -> int -> bool = "leanox_map_into"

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
  words : int array;            (* by module, its object words: see [relocate] *)
  blocks : int array;           (* by proof, where its block is and how long, in words; -1 *)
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

(* The hash of a range of the file, in parallel pieces. *)
let hash ~jobs fd at len =
  let piece = 1 lsl 24 in
  let n = (len + piece - 1) / piece in
  let hs = Parallel.init ~jobs ~grain:1 n (fun i -> hash_file fd (at + i * piece) (min piece (len - i * piece))) in
  Iarray.fold_left (fun h x -> (h * 1000003 + x) land max_int) len hs

(* A proof block, in 32-bit words: a head of [nterms; nlevels; nlists;
   nparams; nnats; nstrs; root], then the universe names, levels, level
   lists, nat and string literals, and the terms the proof adds, seven
   words each: head, operands, support, [latest] and the object word it
   was decoded from. A reference at or above the store's count of its
   kind (terms, levels, lists, names, literals) is the block's own, by
   its place in the block; below, the store's. *)
let head = 7

let push_bytes out s =
  let n = String.length s in
  S.push out n;
  for j = 0 to (n + 3) / 4 - 1 do
    let byte k = if 4*j + k < n then Char.code s.[4*j + k] else 0 in
    S.push out (byte 0 lor (byte 1 lsl 8) lor (byte 2 lsl 16) lor (byte 3 lsl 24))
  done
let read_bytes (buf : Ints.t) at limit =
  let n = Ints.get buf at in
  if n < 0 || at + 1 + (n + 3) / 4 > limit then failwith "store cache: a block's string runs out";
  let s = String.init n (fun k -> Char.chr ((Ints.get buf (at + 1 + k / 4) lsr (8 * (k land 3))) land 255)) in
  s,at + 1 + (n + 3) / 4

(* The block of a proof just decoded into a fresh arena, [trace] holding
   the object word and id of each term it added, in order. *)
let block (s : S.t) (a : S.arena) (trace : S.buffer) root out =
  let n = trace.len / 2 in
  (* The arena's chunks, in the order it took them: its terms are
     numbered through them. *)
  let held = Array.of_list (List.rev a.held) in
  let local x =
    let rec go k = if x >= held.(k) && x < held.(k) + S.chunk then k * S.chunk + x - held.(k) else go (k + 1) in
    go 0 in
  let term x = if x < s.terms then x else s.terms + local x in
  S.push out n; S.push out (a.alevels.len / 3); S.push out (Dynarray.length a.alists);
  S.push out (Dynarray.length a.aparams); S.push out (Dynarray.length a.anats);
  S.push out (Dynarray.length a.astrs); S.push out (term root);
  Dynarray.iter (push_bytes out) a.aparams;
  for i = 0 to a.alevels.len - 1 do S.push out (Ints.get a.alevels.data i) done;
  Dynarray.iter (fun xs -> S.push out (Array.length xs); Array.iter (S.push out) xs) a.alists;
  Dynarray.iter (fun z -> push_bytes out (Z.to_bits z)) a.anats;
  Dynarray.iter (push_bytes out) a.astrs;
  for k = 0 to n - 1 do
    let obj = Ints.get trace.data (2*k) and i = Ints.get trace.data (2*k+1) in
    let w j = Ints.get s.nodes (S.width * i + j) in
    let h = w 0 in
    let kind = h land 15 in
    let a,b,c =
      if kind = S.app || kind = S.lam || kind = S.pi then term (w 1),term (w 2),w 3
      else if kind = S.let_ then term (w 1),term (w 2),term (w 3)
      else if kind = S.proj then w 1,w 2,term (w 3)
      else w 1,w 2,w 3 in
    S.push5 out h a b c (w 4); S.push out (Ints.get s.latest i); S.push out obj
  done

(* Per domain: a block read from the file, and what its terms became. *)
let scratch : (Ints.t ref * Ints.t ref) Domain.DLS.key =
  (Domain.DLS.new_key [@alert "-unsafe_multidomain"]) (fun () -> ref (Ints.make 0 0),ref (Ints.make 0 0))

(* A proof's block put into an arena: its names, levels and lists made
   or found there, then each term, unless the session already made it
   from the same object of the module (as decoding the proof from the
   file would have found it in the arena's memo), a fresh term with its
   references rewritten. So the arena ends as decoding would leave it. *)
let relocate fd blocks_at (blocks : int array) (words : int array) (s : S.t) (a : S.arena) (pr : S.proof) =
  let fail () = failwith "store cache: invalid proof block" in
  let p = pr.root in
  if p < 0 || 2 * p + 1 >= Array.length blocks || blocks.(2*p) < 0 then fail ();
  let at = blocks.(2*p) and len = blocks.(2*p+1) in
  let bufr,mapr = (Domain.DLS.get [@alert "-unsafe_multidomain"]) scratch in
  if Ints.length !bufr < len then bufr := Ints.make (max len (2 * Ints.length !bufr)) 0;
  let buf = !bufr in
  pread fd buf 0 (4 * len) (blocks_at + 4 * at);
  let w i = if i >= len then fail () else Ints.get buf i in
  let n = w 0 and nlv = w 1 and nli = w 2 and npa = w 3 and nna = w 4 and nst = w 5 in
  if n < 0 || nlv < 0 || nli < 0 || npa < 0 || nna < 0 || nst < 0 then fail ();
  let cur = ref head in
  let bytes () = let x,next = read_bytes buf !cur len in cur := next; x in
  let params = Array.init npa (fun _ -> S.arena_param s a (bytes ())) in
  let sp = Array.length s.params and sl = Array.length s.levels / 3 and sli = Array.length s.lists in
  let levels = Array.make nlv 0 in
  let level i x = if x < sl then x else let j = x - sl in if j >= i then fail () else levels.(j) in
  for i = 0 to nlv - 1 do
    let k = w !cur and x = w (!cur + 1) and y = w (!cur + 2) in
    cur := !cur + 3;
    levels.(i) <-
      if k = S.param then S.arena_level s a k (if x < sp then x else params.(x - sp)) 0
      else S.arena_level s a k (level i x) (level i y)
  done;
  let lists = Array.init nli (fun _ ->
    let m = w !cur in
    if m < 0 then fail ();
    let key = List.init m (fun j -> level nlv (w (!cur + 1 + j))) in
    cur := !cur + 1 + m; S.arena_list s a key) in
  let nats = Array.init nna (fun _ -> Z.of_bits (bytes ())) in
  let strs = Array.init nst (fun _ -> bytes ()) in
  if !cur + 7 * n <> len then fail ();
  if Ints.length !mapr < n then mapr := Ints.make (max n (2 * Ints.length !mapr)) 0;
  let map = !mapr in
  let m = pr.source in
  let pages = S.pages a m (words.(m) lsr S.page_bits + 1) in
  let terms = s.terms and nodes = s.nodes and sn = Array.length s.nats and ss = Array.length s.strs in
  let term i x = if x < terms then x else let j = x - terms in if j >= i then fail () else Ints.get map j in
  let mask = 1 lsl S.page_bits - 1 in
  for i = 0 to n - 1 do
    let q = !cur + 7 * i in
    let obj = Ints.get buf (q + 6) in
    let page =
      let g = obj lsr S.page_bits in
      let pg = pages.(g) in
      if pg != S.no_page then pg else (let pg = S.page a in pages.(g) <- pg; pg) in
    let v = Ints.get page (obj land mask) in
    if v > 0 then Ints.set map i (v - 1)
    else begin
      let h = Ints.get buf q and x = Ints.get buf (q + 1) and y = Ints.get buf (q + 2)
      and z = Ints.get buf (q + 3) in
      let k = h land 15 in
      let x,y,z =
        if k = S.app || k = S.lam || k = S.pi then term i x,term i y,z
        else if k = S.let_ then term i x,term i y,term i z
        else if k = S.const then x,(if y < sli then y else lists.(y - sli)),z
        else if k = S.sort then level nlv x,y,z
        else if k = S.proj then x,y,term i z
        else if k = S.nat then S.arena_nat s a nats.(x - sn),y,z
        else if k = S.str then S.arena_str s a strs.(x - ss),y,z
        else x,y,z in
      let id = S.alloc s a in
      let r = S.width * id in
      Ints.set nodes r h; Ints.set nodes (r+1) x; Ints.set nodes (r+2) y; Ints.set nodes (r+3) z;
      Ints.set nodes (r+4) (Ints.get buf (q + 4));
      Ints.set s.latest id (Ints.get buf (q + 5));
      Ints.set page (obj land mask) (id + 1);
      Ints.set map i id
    end
  done;
  term n (w 6)

let read_all fd at len =
  let b = Bytes.create len in
  ignore (Unix.lseek fd at Unix.SEEK_SET);
  let rec go i = if i < len then begin
      let r = Unix.read fd b i (len - i) in
      if r = 0 then raise End_of_file; go (i + r) end in
  go 0; b

let write_all fd (b : Bytes.t) at =
  let n = Bytes.length b in
  ignore (Unix.lseek fd at Unix.SEEK_SET);
  if Unix.write fd b 0 n <> n then failwith "short write"

(* Write the cache of [store] to [file], through a temporary file. *)
let write ~jobs file (store : S.t) (extra : Olean_store.extra) (h : header) =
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
    (* By module, its theorems' proofs, each written once. *)
    let modules = Array.length extra.words in
    let by_module = Array.make modules [] and wanted = Array.make (Array.length store.proofs) false in
    for i = Array.length store.decls - 1 downto 0 do
      match store.decls.(i).kind with
      | S.Thm p when not wanted.(p) && store.proofs.(p).source >= 0 ->
          wanted.(p) <- true;
          let m = store.proofs.(p).source in by_module.(m) <- p :: by_module.(m)
      | _ -> ()
    done;
    Array.iteri (fun m ps -> by_module.(m) <- List.sort Int.compare ps) by_module;
    let blocks = Array.make (2 * Array.length store.proofs) (-1) in
    let cursor = Atomic.make blocks_at in
    ignore (Parallel.init ~jobs ~grain:1 modules (fun m ->
      if by_module.(m) <> [] then begin
        let arena = S.arena () and trace = S.buffer () and out = S.buffer ~capacity:65536 () in
        let starts = List.map (fun p ->
          trace.len <- 0;
          let start = out.len in
          let root = extra.traced trace arena store.proofs.(p) in
          block store arena trace root out;
          S.clear store arena;
          p,start,out.len - start) by_module.(m) in
        let at = Atomic.fetch_and_add cursor (4 * out.len) in
        pwrite fd out.data 0 (4 * out.len) at;
        List.iter (fun (p,start,len) ->
          blocks.(2*p) <- (at - blocks_at) / 4 + start; blocks.(2*p+1) <- len) starts
      end));
    let meta_at = up (Atomic.get cursor) in
    let meta = Marshal.to_bytes
        { terms; levels = store.levels; lists = store.lists; nats = store.nats; strs = store.strs;
          params = store.params; decls = store.decls; order = store.order; ids = store.ids;
          cases = store.cases; matchers = store.matchers;
          proofs = Array.mapi (fun p (pr : S.proof) -> { pr with root = p }) store.proofs; words = extra.words; blocks } [] in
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
    let terms = m.terms and np = Array.length m.proofs in
    if terms < 0 || terms > S.max_terms || h.nodes_at mod align <> 0 || h.latest_at mod align <> 0
       || not (in_body h.nodes_at (up (4 * S.width * terms)))
       || not (in_body h.latest_at (up (4 * terms)))
       || not (in_body h.blocks_at (h.meta_at - h.blocks_at))
       || Array.length m.blocks <> 2 * np || Array.length m.cases <> Array.length m.decls
       || Array.length m.matchers <> Array.length m.decls || Array.length m.order > Array.length m.decls
       || Array.length m.levels mod 3 <> 0 then invalid "malformed sections";
    let blocks_words = (h.meta_at - h.blocks_at) / 4 in
    for p = 0 to np - 1 do
      let at = m.blocks.(2*p) and len = m.blocks.(2*p+1) in
      if at <> -1 && (at < 0 || len < head || at + len > blocks_words) then invalid "malformed block index";
      let pr = m.proofs.(p) in
      if pr.source >= Array.length m.words || pr.root <> p then invalid "malformed proofs"
    done;
    Array.iter (fun (d : S.decl) -> match d.kind with
      | S.Thm p when p < 0 || p >= np || m.blocks.(2*p) < 0 -> invalid "a theorem without its proof"
      | _ -> ()) m.decls;
    let nodes = Ints.reserve (S.width * S.max_terms) and latest = Ints.reserve S.max_terms in
    if not (map_into nodes fd h.nodes_at (4 * S.width * terms) && map_into latest fd h.latest_at (4 * terms))
    then (Ints.unreserve nodes; Ints.unreserve latest; invalid "cannot be mapped");
    phase "map";
    let constant s = Option.value ~default:(-1) (Hashtbl.find_opt m.ids s) in
    let blocks = m.blocks and words = m.words and blocks_at = h.blocks_at in
    let store =
      { S.nodes; terms; latest; levels = m.levels; lists = m.lists; nats = m.nats; strs = m.strs;
        params = m.params; decls = m.decls; order = m.order; ids = m.ids; ops = S.operations m.decls;
        cases = m.cases; matchers = m.matchers; known = S.known constant;
        proofs = m.proofs; chunks = S.chunks terms;
        decode = relocate fd blocks_at blocks words; checked = ignore } in
    phase "derive";
    (* The descriptor stays open: workers read the blocks through it. *)
    Ok store
  with
  | Invalid why -> close (); Error why
  | Unix.Unix_error (e,_,_) -> close (); Error (Unix.error_message e)
  | Failure why | Invalid_argument why -> close (); Error why
  | End_of_file -> close (); Error "truncated"

(* Build the store from the files and write its cache to [file]: the
   store built, what else the load gives, and the store mapped from the
   file just written, or why there is none. *)
let rebuild ~jobs file root dirs =
  let header = ref None in
  let store,extra = Olean_store.load ~jobs ~dirs root
      ~opened:(fun g -> header := Some (try Ok (describe root dirs g) with e -> Error e)) in
  let phase = Olean_store.phases () in
  match match !header with Some (Ok h) -> write ~jobs file store extra h | Some (Error e) -> raise e | None -> () with
  | exception e -> store,extra,Error ("not written: " ^ Printexc.to_string e)
  | () ->
      phase "write";
      store,extra,(match open_ ~jobs file root dirs with Ok c -> Ok c | Error why -> Error ("just written is " ^ why))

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
          | _,extra,Ok cached -> extra.release (); cached
          | store,_,Error why -> Printf.eprintf "leanox: store cache %s %s\n%!" file why; store
