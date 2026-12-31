(* Byte offsets throughout. Parallel workers use positional I/O on the
   same descriptor. Only the coordinator uses the seek-based helpers. *)
external pread : Unix.file_descr -> Ints.t -> int -> int -> int -> unit = "leanox_pread"
external pread_bytes : Unix.file_descr -> bytes -> int -> int -> int -> unit = "leanox_pread_bytes"
external pwrite : Unix.file_descr -> Ints.t -> int -> int -> int -> unit = "leanox_pwrite"
external hash_file : Unix.file_descr -> int -> int -> int = "leanox_hash_file"
external map_into : Ints.t -> Unix.file_descr -> int -> int -> bool = "leanox_map_into"

(* The hash of a range of the file, in parallel pieces. *)
let hash ~jobs fd at len =
  let piece = 1 lsl 24 in
  let n = (len + piece - 1) / piece in
  let hs = Parallel.init ~jobs ~grain:1 n (fun i -> hash_file fd (at + i * piece) (min piece (len - i * piece))) in
  Iarray.fold_left (fun h x -> (h * 1000003 + x) land max_int) len hs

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

(* Reserve a real writer before paying for the on-disk proof layout.
   A failed open leaves the directory available to readers. *)
type output = { path : string; temp : string; fd : Unix.file_descr }

let rec mkdirs dir =
  if not (Sys.file_exists dir) then begin
    mkdirs (Filename.dirname dir);
    try Unix.mkdir dir 0o755 with Unix.Unix_error (Unix.EEXIST,_,_) -> ()
  end

let create path =
  mkdirs (Filename.dirname path);
  let nonce = Random.State.bits (Random.State.make_self_init ()) in
  let temp = Printf.sprintf "%s.%d.%d.tmp" path (Unix.getpid ()) nonce in
  let fd = Unix.openfile temp [O_RDWR; O_CREAT; O_EXCL; O_CLOEXEC] 0o644 in
  { path; temp; fd }

let remove out = try Unix.unlink out.temp with Unix.Unix_error _ -> ()

let discard out =
  (try Unix.close out.fd with Unix.Unix_error _ -> ());
  remove out

(* Publish only a complete, closed file. Never close a descriptor twice,
   even when rename fails and another domain has reused its number. *)
let publish out write =
  try
    Fun.protect ~finally:(fun () -> Unix.close out.fd) (fun () -> write out.fd);
    Unix.rename out.temp out.path;
    Ok ()
  with exn -> remove out; Error exn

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

(* The build that writes and reads a cache: its format and the
   executable, so a new build never trusts an old build's file. *)
let identity format =
  let exe = try Unix.realpath Sys.executable_name with _ -> Sys.executable_name in
  Digest.string (Marshal.to_string (format,exe,stamp exe,Sys.big_endian,Sys.word_size) [])

(* After writing OWN, remove the other files of DIR that [same] says
   cache the same thing, all but the KEEP most recently written: a
   reader that has one mapped keeps it until it is done. *)
let sweep ~keep ~same own =
  let dir = Filename.dirname own and name = Filename.basename own in
  let others = try Sys.readdir dir with Sys_error _ -> [||] in
  let dated = List.filter_map (fun f ->
    if f = name || not (same f) then None
    else let path = Filename.concat dir f in
      match Unix.stat path with
      | s -> Some (s.Unix.st_mtime,path)
      | exception Unix.Unix_error _ -> None) (Array.to_list others) in
  List.iteri (fun i (_,path) -> if i >= keep then try Sys.remove path with Sys_error _ -> ())
    (List.sort (fun (a,_) (b,_) -> Float.compare b a) dated)

(* One writer at a time in a directory. The lock goes with the process,
   however it ends. Without [wait], None when another holds it. *)
let exclusively ~wait dir f =
  mkdirs dir;
  let fd = Unix.openfile (Filename.concat dir "writing.lock") [O_RDWR; O_CREAT; O_CLOEXEC] 0o644 in
  Fun.protect ~finally:(fun () -> Unix.close fd) (fun () ->
    match Unix.lockf fd (if wait then F_LOCK else F_TLOCK) 0 with
    | () -> Some (f ())
    | exception Unix.Unix_error ((EACCES | EAGAIN),_,_) -> None)

(* Run this executable with ARGS and do not wait for it. What it says
   goes to write.log in DIR, which must be writable. *)
let detach dir args =
  mkdirs dir;
  Unix.access dir [W_OK];
  let log = Unix.openfile (Filename.concat dir "write.log")
      [O_WRONLY; O_CREAT; O_TRUNC; O_APPEND; O_CLOEXEC] 0o644 in
  Fun.protect ~finally:(fun () -> Unix.close log) (fun () ->
    let null = Unix.openfile "/dev/null" [O_RDONLY; O_CLOEXEC] 0 in
    Fun.protect ~finally:(fun () -> Unix.close null) (fun () ->
      let exe = Sys.executable_name in
      ignore (Unix.create_process exe (Array.of_list (exe :: args)) null log log)))

(* What a detached process does first: leave the terminal's session, so
   closing it is no signal, and give way to everything else. *)
let retire () =
  (try ignore (Unix.setsid ()) with Unix.Unix_error _ -> ());
  ignore (Unix.nice 10)
