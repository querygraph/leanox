(* The operating system as Lean's IO sees it: file handles and the
   standard streams, paths and metadata, the environment, clocks, the
   platform and the build. Each function follows Lean's own runtime,
   including how an errno becomes an IO.Error, so compiled Lean code sees
   the same results and the same messages.

   A function that can fail returns EST.Out: ok (tag 0) or error (tag 1),
   each with one field. A function in BaseIO cannot fail and returns its
   value bare. The world token never arrives. *)
open Ir_value

(* The current streams and heartbeat count belong to each domain, as they
   belong to each thread in Lean. *)
[@@@alert "-unsafe_multidomain"]

external lean_io_error : Unix.error -> int * int * string = "leanox_io_error"
external stat : string -> bool -> int * int * int * int * int * int * int = "leanox_stat"
(* A process that runs several of Lean's main programs in turn (ir_main
   --compile-many) turns IO.Process.exit into this exception, caught
   where that program was called. Lean code between unwinds without
   running, as it would at a real exit. *)
exception Exit_requested of int
let exit_returns = Atomic.make false

let mono_nanos = Ir_profile.mono_nanos
external realtime : unit -> int * int = "leanox_realtime"
external flock : Unix.file_descr -> int -> bool -> bool = "leanox_flock"
external host_target : unit -> string = "leanox_target"
external waitpid : int -> bool -> int = "leanox_waitpid"
external rename_if_new : string -> string -> unit = "leanox_rename_if_new"

let nat = of_int
let some v = of_option (Some v)
let none = unit
let option s = of_option (Option.map of_string s)

(* A constructor with object fields and one UInt32 after them. *)
let with_u32 tag fields n =
  let scalars = Bytes.make 4 '\000' in
  Bytes.set_int32_le scalars 0 (Int32.of_int n);
  with_scalars tag fields scalars

(* The IO.Error for an errno, with the constructor and details Lean's
   runtime gives it. Some constructors name the file. *)
let io_error ?file ?message e =
  let kind,code,details = lean_io_error e in
  let details = of_string (Option.value message ~default:details) in
  let fields = match kind with
    | 10 | 11 -> [|of_string (Option.value file ~default:""); details|]
    | 0 | 12 | 13 | 14 | 15 | 16 -> [|option file; details|]
    | _ -> [|details|] in
  with_u32 kind fields code

let user_error msg = obj 18 [|of_string msg|]

(* Run an action that can fail. *)
exception Lean_error of value
let result ?file f =
  match f () with
  | v -> obj 0 [|v|]
  | exception Unix.Unix_error (e,_,_) -> obj 1 [|io_error ?file e|]
  | exception Lean_error e -> obj 1 [|e|]

let rec retry f = try f () with Unix.Unix_error (Unix.EINTR,_,_) -> retry f

(* Lean reports the compiler's target, even on a newer host OS. *)
let target () = match Ffi_flags.target with
  | Some triple -> triple
  | None -> host_target ()

(* A Lean build may omit its target. OS queries still work in that case. *)
let on system =
  let triple = match target () with "" -> host_target () | t -> t in
  let parts = String.split_on_char '-' triple in
  List.mem system parts ||
  match parts with
  | _ :: _ :: os :: _ -> String.starts_with ~prefix:system os
  | _ -> false

(* A file handle reads ahead into a buffer, as C's FILE does. Writes go
   straight to the descriptor. Switching from reading to writing drops
   what was read ahead, and the write goes where the C library under Lean
   puts it: where the program stopped reading with glibc, after what was
   read ahead on macOS. A lock makes each operation atomic across
   domains. *)
type handle = {
  fd : Unix.file_descr;
  lock : Mutex.t;
  buffer : Bytes.t;
  mutable start : int;
  mutable stop : int;
  mutable closed : bool;
  (* A child's output: its taken standard input, closed before this
     handle reads if the reader is the job that last wrote the input. *)
  mutable closes_first : t option;
  (* A child's taken standard input, and the job that last wrote it
     (None outside tasks), or None if nothing was written yet. *)
  mutable taken : bool;
  mutable writer : Ir_task.cell option option;
}
and t = handle
type foreign += Handle of handle

let handle v = match to_foreign v with
  | Handle h -> h
  | _ -> fail "expected a handle, found a %s" (kind v)

let wrap fd =
  {fd;lock=Mutex.create ();buffer=Bytes.create 16384;start=0;stop=0;closed=false;closes_first=None;
   taken=false;writer=None}

let close h =
  if not h.closed then begin
    h.closed <- true; try Unix.close h.fd with Unix.Unix_error _ -> ()
  end

(* An opened file closes when the collector finds it unreachable, as
   Lean's handle closes when its last reference goes, unless it was
   closed already, since its descriptor may since name another file. *)
let opened_handle fd =
  let h = wrap fd in
  Gc.finalise (fun h -> Mutex.protect h.lock (fun () -> close h)) h;
  h

let opened fd = of_foreign (Handle (opened_handle fd))

let same_job a b = match a,b with
  | None,None -> true | Some a,Some b -> a == b | _ -> false

let fill h =
  h.start < h.stop || begin
    Option.iter (fun i -> Mutex.protect i.lock (fun () ->
      match i.writer with
      | Some w when same_job w (Ir_task.current_task ()) -> h.closes_first <- None; close i
      | _ -> ())) h.closes_first;
    let n = retry (fun () -> Unix.read h.fd h.buffer 0 (Bytes.length h.buffer)) in
    h.start <- 0; h.stop <- n; n > 0
  end

let discard h = h.start <- 0; h.stop <- 0

(* The position the program sees, before what was read ahead (ftell). *)
let position h = Unix.lseek h.fd 0 Unix.SEEK_CUR - (h.stop - h.start)

(* Up to n bytes, fewer only at the end of the file, as fread. *)
let read h n =
  let b = Buffer.create (min n 65536) in
  while Buffer.length b < n && fill h do
    let k = min (n - Buffer.length b) (h.stop - h.start) in
    Buffer.add_subbytes b h.buffer h.start k;
    h.start <- h.start + k
  done;
  Buffer.contents b

(* Text up to and including the next newline. *)
let get_line h =
  let b = Buffer.create 80 in
  let rec loop () =
    if fill h then
      match Bytes.index_from_opt h.buffer h.start '\n' with
      | Some i when i < h.stop ->
          Buffer.add_subbytes b h.buffer h.start (i + 1 - h.start); h.start <- i + 1
      | _ ->
          Buffer.add_subbytes b h.buffer h.start (h.stop - h.start);
          h.start <- h.stop; loop () in
  loop ();
  Buffer.contents b

(* A taken input closes when the task that last wrote it finishes: Lean
   closes it when its last reference goes, and Lean's own code (as
   IO.Process.output does) writes it from a task that holds the only
   reference. Called with the handle's lock held. *)
let note_writer h =
  if h.taken then
  let job = Ir_task.current_task () in
  let fresh = match h.writer with Some w -> not (same_job w job) | None -> true in
  h.writer <- Some job;
  match job with
  | Some c when fresh ->
      Ir_task.on_fill c (fun _ -> Mutex.protect h.lock (fun () ->
        match h.writer with Some (Some w) when w == c -> close h | _ -> ()))
  | _ -> ()

let write h s =
  note_writer h;
  if on "linux" && h.start < h.stop then ignore (Unix.lseek h.fd (position h) Unix.SEEK_SET);
  discard h; ignore (Unix.write_substring h.fd s 0 (String.length s))

let locked h f = Mutex.protect h.lock (fun () ->
  if h.closed then raise (Unix.Unix_error (Unix.EBADF,"",""));
  f h)

(* The open flags of Lean's FS.Mode: read, write, writeNew, readWrite,
   append, as fopen's r, w, wx, r+ and a. *)
let mode_flags = function
  | 0 -> [Unix.O_RDONLY]
  | 1 -> [O_WRONLY;O_CREAT;O_TRUNC]
  | 2 -> [O_WRONLY;O_CREAT;O_TRUNC;O_EXCL]
  | 3 -> [O_RDWR]
  | 4 -> [O_WRONLY;O_CREAT;O_APPEND]
  | m -> fail "unknown file mode %d" m

let host arity f = closure (Host f) arity []

(* An FS.Stream over a handle: flush, read, write, getLine, putStr, isTty. *)
let stream h =
  let io f = result (fun () -> locked h f) in
  obj 0 [|
    host 1 (fun _ -> io (fun _ -> unit));
    host 2 (function n :: _ -> io (fun h -> of_bytes (read h (to_int n)))
                   | _ -> fail "stream read");
    host 2 (function s :: _ -> let s = to_bytes s in io (fun h -> write h s; unit)
                   | _ -> fail "stream write");
    host 1 (fun _ -> io (fun h -> of_string (get_line h)));
    host 2 (function s :: _ -> let s = to_string s in io (fun h -> write h s; unit)
                   | _ -> fail "stream putStr");
    host 1 (fun _ -> of_bool (Unix.isatty h.fd));
  |]

(* The process's standard handles, and each domain's current streams. *)
let standard = Array.map wrap [|Unix.stdin;Unix.stdout;Unix.stderr|]
let streams = Domain.DLS.new_key (fun () -> Array.map stream standard)

let swap i s =
  let current = Domain.DLS.get streams in
  let old = current.(i) in
  current.(i) <- s; old

(* True while module initializers run; the initializer driver sets it. *)
let initializing = Atomic.make false

let metadata ~follow path =
  let asec,ansec,msec,mnsec,size,links,kind = stat path follow in
  let time sec nsec = with_u32 0 [|nat sec|] nsec in
  let scalars = Bytes.make 17 '\000' in
  Bytes.set_int64_le scalars 0 (Int64.of_int size);
  Bytes.set_int64_le scalars 8 (Int64.of_int links);
  Bytes.set_uint8 scalars 16 kind;
  with_scalars 0 [|time asec ansec; time msec mnsec|] scalars

let read_dir path =
  let d = Unix.opendir path in
  Fun.protect ~finally:(fun () -> Unix.closedir d) (fun () ->
    let rec loop acc = match Unix.readdir d with
      | "." | ".." -> loop acc
      | name -> loop (obj 0 [|of_string path; of_string name|] :: acc)
      | exception End_of_file -> List.rev acc in
    of_array (Array.of_list (loop [])))

let random_bytes n =
  let buf = Bytes.create n in
  let fd = Unix.openfile "/dev/urandom" [O_RDONLY; O_CLOEXEC] 0 in
  Fun.protect ~finally:(fun () -> Unix.close fd) (fun () ->
    let rec fill pos =
      if pos = n then Bytes.unsafe_to_string buf else
      match retry (fun () -> Unix.read fd buf pos (n-pos)) with
      | 0 -> raise (Unix.Unix_error (Unix.EIO,"read","/dev/urandom"))
      | count -> fill (pos + count) in
    fill 0)

(* A child process. Lean closes the parent's end of a child's piped
   standard input when its last reference goes, which tells the child its
   input ended. Lean's code takes a child's input (takeStdin) to drop it
   apart from the child: it writes the input and drops it, either before
   reading the child's output or (IO.Process.output since 4.37) in a task
   of its own. So a taken input closes when the job that last wrote it
   reads the child's output or finishes, or when the parent waits for the
   child. One taken but never written stays open until that wait. *)
type process = {pid : int; input : handle option; setsid : bool}
type foreign += Process of process

let strings a = Array.map to_string (to_array a)

(* Lean's Stdio: piped 0, inherit 1, null 2. For each standard stream,
   the descriptor the child gets and the handle the parent keeps. *)
let stream_ends i mode =
  match mode with
  | 0 ->
      let r,w = Unix.pipe ~cloexec:true () in
      if i = 0 then r,Some (opened_handle w) else w,Some (opened_handle r)
  | 1 -> [|Unix.stdin;Unix.stdout;Unix.stderr|].(i),None
  | _ -> Unix.openfile "/dev/null" [O_RDWR;O_CLOEXEC] 0,None

(* ETXTBSY, which has no name in Unix. *)
let text_busy = Unix.EUNKNOWNERR 26

(* SpawnArgs: the StdioConfig (three Stdio bytes), cmd, args, cwd, env,
   then the bytes inheritEnv and setsid. *)
let spawn_child v =
  if not (is_ctor v) then fail "spawn: unexpected arguments %s" (kind v);
  let config = field v 0 and cmd = to_string (field v 1) and args = field v 2
  and cwd = field v 3 and env = field v 4 in
  let ends = Array.init 3 (fun i -> stream_ends i (u8_of config i)) in
  let child_fds = Array.map fst ends in
  let owned = List.filter (fun fd -> not (List.memq fd [Unix.stdin;Unix.stdout;Unix.stderr]))
      (Array.to_list child_fds) in
  let cwd = Option.map to_string (to_option cwd) in
  let spawn = Ir_environment.spawn ~inherit_env:(u8_of v 0 <> 0)
    ~changes:(Array.to_list (to_array env)) in
  let setsid = u8_of v 1 <> 0 in
  (* Lean 4.37 reports a failed spawn as an error naming the command, or
     the working directory when that is not a directory. *)
  let failed e =
    let not_dir d = match (Unix.stat d).st_kind with
      | Unix.S_DIR -> None | _ -> Some Unix.ENOTDIR
      | exception Unix.Unix_error (e,_,_) -> Some e in
    match Option.bind cwd (fun d -> Option.map (fun e -> d,e) (not_dir d)) with
    | Some (d,e) -> Lean_error (io_error ~file:d e)
    | None -> Lean_error (io_error ~file:cmd e) in
  let pid = Fun.protect ~finally:(fun () -> List.iter Unix.close owned) (fun () ->
    let start () = spawn cmd (Array.append [|cmd|] (strings args)) cwd child_fds setsid in
    try
      (* Linux runs no file that is open for writing. Lean closes a
         handle with its last reference, here the collector does. *)
      try start () with Unix.Unix_error (e,_,_) when e = text_busy -> Gc.full_major (); start ()
    with Unix.Unix_error (e,_,_) -> raise (failed e)) in
  let parent i = match snd ends.(i) with Some h -> of_foreign (Handle h) | None -> unit in
  obj 0 [|parent 0; parent 1; parent 2; of_foreign (Process {pid;input=snd ends.(0);setsid})|]

(* A Child: its three standard streams, then the process. *)
let process v =
  match if is_ctor v && nfields v = 4 then Some (to_foreign (field v 3)) else None with
  | Some (Process p) -> p
  | _ -> fail "expected a child process, found a %s" (kind v)

(* Network addresses as libuv reads and writes them (inet_pton and
   inet_ntop), which Lean uses. An IPv4 address is its four octets, an
   IPv6 address its eight 16-bit segments. *)
let ipv4_of_string s =
  let parts = String.split_on_char '.' s in
  let octet p =
    let n = String.length p in
    if n = 0 || n > 3 || (n > 1 && p.[0] = '0') || not (String.for_all (fun c -> c >= '0' && c <= '9') p)
    then None else let v = int_of_string p in if v > 255 then None else Some v in
  match List.map octet parts with
  | [Some a;Some b;Some c;Some d] -> Some [|a;b;c;d|]
  | _ -> None

let ipv6_of_string s =
  let s = match String.index_opt s '%' with Some i -> String.sub s 0 i | None -> s in
  let hex c = match c with
    | '0'..'9' -> Some (Char.code c - 48) | 'a'..'f' -> Some (Char.code c - 87)
    | 'A'..'F' -> Some (Char.code c - 55) | _ -> None in
  (* Groups before and after "::", the last of which may be dotted IPv4. *)
  let group g =
    if String.length g = 0 || String.length g > 4 then None
    else String.fold_left (fun acc c -> match acc,hex c with
      | Some v,Some d -> Some (v * 16 + d) | _ -> None) (Some 0) g in
  let groups part =
    if part = "" then Some [] else
    let gs = String.split_on_char ':' part in
    let rec go = function
      | [] -> Some []
      | [last] when String.contains last '.' ->
          Option.map (fun o -> [o.(0) * 256 + o.(1); o.(2) * 256 + o.(3)]) (ipv4_of_string last)
      | g :: rest -> (match group g,go rest with Some v,Some r -> Some (v :: r) | _ -> None) in
    go gs in
  let words = match String.split_on_char ':' s with
    | _ when String.length s >= 2 && String.sub s 0 1 = ":" && String.sub s 0 2 <> "::" -> None
    | _ ->
        let n = String.length s in
        let rec find i = if i + 1 >= n then None
          else if s.[i] = ':' && s.[i+1] = ':' then Some i else find (i + 1) in
        match find 0 with
        | None -> (match groups s with Some w when List.length w = 8 -> Some w | _ -> None)
        | Some i ->
            let before = String.sub s 0 i and after = String.sub s (i + 2) (n - i - 2) in
            if (after <> "" && after.[0] = ':') || (before <> "" && before.[String.length before - 1] = ':')
               || (String.length after >= 1 && after.[String.length after - 1] = ':') then None else
            match groups before,groups after with
            | Some b,Some a when List.length b + List.length a <= 7 ->
                Some (b @ List.init (8 - List.length b - List.length a) (fun _ -> 0) @ a)
            | _ -> None in
  Option.map Array.of_list words

let ipv6_to_string w =
  (* The longest run of two or more zero segments, the first if tied. *)
  let best = ref (-1,0) and cur = ref (-1,0) in
  for i = 0 to 7 do
    if w.(i) = 0 then begin
      let b,l = !cur in cur := (if b < 0 then (i,1) else (b,l+1));
      if snd !cur > snd !best then best := !cur
    end else cur := (-1,0)
  done;
  let base,len = if snd !best < 2 then (-1,0) else !best in
  let b = Buffer.create 40 in
  (try for i = 0 to 7 do
    if base >= 0 && i >= base && i < base + len then (if i = base then Buffer.add_char b ':')
    else begin
      if i <> 0 then Buffer.add_char b ':';
      if i = 6 && base = 0 && (len = 6 || (len = 7 && w.(7) <> 1) || (len = 5 && w.(5) = 0xffff))
      then begin
        Printf.bprintf b "%d.%d.%d.%d" (w.(6) lsr 8) (w.(6) land 255) (w.(7) lsr 8) (w.(7) land 255);
        raise Exit
      end;
      Printf.bprintf b "%x" w.(i)
    end
  done with Exit -> ());
  if base >= 0 && base + len = 8 then Buffer.add_char b ':';
  Buffer.contents b

let words what v = Array.map (small what) (to_array v)
let address ws = some (of_array (Array.map of_int ws))

(* Individual timings follow Lean's current stderr stream. *)
let report ctx message =
  let stderr = (Domain.DLS.get streams).(2) in
  if is_ctor stderr then
    ignore (ctx.apply (field stderr 4) [of_string message; unit])

(* Resolve once at startup. A build may replace the runner, and a Lean
   action may change directory before looking up a sibling executable. *)
let app_path = result (fun () ->
  let path = Sys.executable_name in
  match Unix.realpath path with
  | resolved -> of_string resolved
  | exception Unix.Unix_error (Unix.ENOENT,_,_) ->
      (* The executable can disappear between exec and module startup. *)
      let parent = Unix.realpath (Filename.dirname path) in
      of_string (Filename.concat parent (Filename.basename path)))

let version = Array.of_list (List.map int_of_string (String.split_on_char '.' Compact.version))

let resolve name : (context -> value list -> value option) option =
  let ok = Option.some in
  let path_io f = Some (fun _ -> function
    | p :: rest -> let p = to_string p in ok (result ~file:p (fun () -> f p rest))
    | _ -> None) in
  let handle_io f = Some (fun _ -> function
    | h :: rest -> let h = handle h in ok (result (fun () -> locked h (fun h -> f h rest)))
    | _ -> None) in
  let constant v = Some (fun _ _ -> ok v) in
  let then_call f = Some (fun ctx args -> ok (f ctx args)) in
  match name with
  (* Handles. *)
  | "IO.FS.Handle.mk" -> path_io (fun p -> function
      | [m] -> opened (Unix.openfile p (Unix.O_CLOEXEC :: mode_flags (to_int m)) 0o666)
      | _ -> fail "Handle.mk")
  | "IO.FS.Handle.read" -> handle_io (fun h -> function
      | [n] -> of_bytes (read h (to_int n)) | _ -> fail "Handle.read")
  | "IO.FS.Handle.getLine" -> handle_io (fun h _ -> of_string (get_line h))
  | "IO.FS.Handle.write" -> handle_io (fun h -> function
      | [s] -> write h (to_bytes s); unit | _ -> fail "Handle.write")
  | "IO.FS.Handle.putStr" -> handle_io (fun h -> function
      | [s] -> write h (to_string s); unit | _ -> fail "Handle.putStr")
  | "IO.FS.Handle.flush" -> handle_io (fun _ _ -> unit)
  | "IO.FS.Handle.rewind" -> handle_io (fun h _ ->
      discard h; ignore (Unix.lseek h.fd 0 Unix.SEEK_SET); unit)
  | "IO.FS.Handle.truncate" -> handle_io (fun h _ ->
      let p = position h in discard h; ignore (Unix.lseek h.fd p Unix.SEEK_SET);
      Unix.ftruncate h.fd p; unit)
  | "IO.FS.Handle.lock" -> handle_io (fun h -> function
      | [ex] -> ignore (flock h.fd (if to_bool ex then 2 else 1) true); unit
      | _ -> fail "Handle.lock")
  | "IO.FS.Handle.tryLock" -> handle_io (fun h -> function
      | [ex] -> of_bool (flock h.fd (if to_bool ex then 2 else 1) false)
      | _ -> fail "Handle.tryLock")
  | "IO.FS.Handle.unlock" -> handle_io (fun h _ -> ignore (flock h.fd 0 true); unit)
  | "IO.FS.Handle.isTty" -> Some (fun _ -> function
      | [h] -> ok (of_bool (Unix.isatty (handle h).fd)) | _ -> None)
  (* The standard streams. *)
  | "IO.getStdin" -> Some (fun _ _ -> ok (Domain.DLS.get streams).(0))
  | "IO.getStdout" -> Some (fun _ _ -> ok (Domain.DLS.get streams).(1))
  | "IO.getStderr" -> Some (fun _ _ -> ok (Domain.DLS.get streams).(2))
  | "IO.setStdin" -> Some (fun _ -> function [s] -> ok (swap 0 s) | _ -> None)
  | "IO.setStdout" -> Some (fun _ -> function [s] -> ok (swap 1 s) | _ -> None)
  | "IO.setStderr" -> Some (fun _ -> function [s] -> ok (swap 2 s) | _ -> None)
  (* Paths. *)
  | "IO.FS.realPath" -> path_io (fun p _ -> of_string (Unix.realpath p))
  | "IO.FS.createDir" -> path_io (fun p _ -> Unix.mkdir p 0o777; unit)
  | "IO.FS.removeDir" -> path_io (fun p _ -> Unix.rmdir p; unit)
  | "IO.FS.removeFile" -> path_io (fun p _ -> Unix.unlink p; unit)
  | "IO.FS.rename" -> path_io (fun p -> function
      | [q] -> Unix.rename p (to_string q); unit | _ -> fail "rename")
  (* Lean names both paths in the error. *)
  | "IO.FS.renameIfNew" -> Some (fun _ -> function
      | [p;q] -> let p = to_string p and q = to_string q in
          ok (result ~file:(p ^ " and/or " ^ q) (fun () -> rename_if_new p q; unit))
      | _ -> None)
  | "IO.FS.hardLink" -> path_io (fun p -> function
      | [q] -> Unix.link p (to_string q); unit | _ -> fail "hardLink")
  | "IO.Prim.setAccessRights" -> path_io (fun p -> function
      | [m] -> Unix.chmod p (to_int m); unit | _ -> fail "setAccessRights")
  | "System.FilePath.readDir" -> path_io (fun p _ -> read_dir p)
  | "System.FilePath.metadata" -> path_io (fun p _ -> metadata ~follow:true p)
  | "System.FilePath.symlinkMetadata" -> path_io (fun p _ -> metadata ~follow:false p)
  | "IO.FS.createTempFile" -> Some (fun _ _ -> ok (result (fun () ->
      let p = Filename.temp_file "tmp." "" in
      obj 0 [|opened (Unix.openfile p [O_RDWR;O_CLOEXEC] 0o600); of_string p|])))
  | "IO.FS.createTempDir" -> Some (fun _ _ -> ok (result (fun () ->
      of_string (Filename.temp_dir "tmp." ""))))
  | "IO.currentDir" | "IO.Process.getCurrentDir" | "Std.Internal.UV.System.cwd" ->
      Some (fun _ _ -> ok (result (fun () -> of_string (Unix.getcwd ()))))
  | "IO.Process.setCurrentDir" | "Std.Internal.UV.System.chdir" -> path_io (fun p _ -> Unix.chdir p; unit)
  | "IO.appPath" | "Std.Internal.UV.System.exePath" -> constant app_path
  (* The process and its environment. *)
  | "IO.getEnv" -> Some (fun _ -> function [v] -> ok (option (Ir_environment.get (to_string v))) | _ -> None)
  | "IO.Process.spawn" -> Some (fun _ -> function
      | [args] -> ok (result (fun () -> spawn_child args)) | _ -> None)
  | "IO.Process.Child.wait" -> Some (fun _ -> function
      | [_;child] -> let p = process child in
          Option.iter (fun h -> Mutex.protect h.lock (fun () -> close h)) p.input;
          ok (result (fun () -> nat (waitpid p.pid true)))
      | _ -> None)
  | "IO.Process.Child.tryWait" -> Some (fun _ -> function
      | [_;child] -> ok (result (fun () ->
          match waitpid (process child).pid false with -1 -> none | n -> some (nat n)))
      | _ -> None)
  (* Lean 4.37: SIGTERM, or SIGKILL when forced, to the child's process
     group if it has its own session; nothing left to kill is no error. *)
  | "IO.Process.Child.kill" -> Some (fun _ -> function
      | [_;child;force] -> ok (result (fun () ->
          let p = process child in
          let signal = if to_bool force then Sys.sigkill else Sys.sigterm in
          (try Unix.kill (if p.setsid then - p.pid else p.pid) signal
           with Unix.Unix_error (Unix.ESRCH,_,_) -> ());
          unit))
      | _ -> None)
  | "IO.Process.Child.pid" -> Some (fun _ -> function
      | [_;child] -> ok (nat (process child).pid) | _ -> None)
  | "IO.Process.Child.takeStdin" -> Some (fun _ -> function
      | [_;child] ->
          let proc = process child in
          let input = field child 0 and out = field child 1 and err = field child 2 in
          List.iter (fun s -> if not (is_num s) then
            Mutex.protect (handle s).lock (fun () -> (handle s).closes_first <- proc.input)) [out;err];
          Option.iter (fun i -> Mutex.protect i.lock (fun () -> i.taken <- true)) proc.input;
          ok (result (fun () -> obj 0 [|input; obj 0 [|unit;out;err;field child 3|]|]))
      | _ -> None)
  | "IO.Process.getPID" -> Some (fun _ _ -> ok (nat (Unix.getpid ())))
  | "IO.Process.exit" -> Some (fun _ -> function
      | [c] -> if Atomic.get exit_returns then raise (Exit_requested (to_int c)) else exit (to_int c)
      | _ -> None)
  | "IO.Process.forceExit" -> Some (fun _ -> function [c] -> Unix._exit (to_int c) | _ -> None)
  | "IO.getRandomBytes" -> Some (fun _ -> function
      | [n] -> ok (result (fun () -> of_bytes (random_bytes (to_int n)))) | _ -> None)
  | "IO.getTID" -> Some (fun _ _ -> ok (nat (Domain.self () :> int)))
  | "IO.initializing" -> Some (fun _ _ -> ok (of_bool (Atomic.get initializing)))
  (* Allocation heartbeats (Ir_heartbeat); Ir_kernel_scope meters
     kernel work separately for each task. *)
  | "IO.getNumHeartbeats" -> Some (fun _ _ -> ok (of_int !(Ir_heartbeat.here ())))
  | "IO.setNumHeartbeats" -> Some (fun _ -> function
      | [n] ->
          let n = to_z n in
          Ir_heartbeat.here () := (if Z.fits_int n then Z.to_int n else max_int); ok unit
      | _ -> None)
  (* Clocks. *)
  | "IO.monoNanosNow" -> Some (fun _ _ -> ok (nat (mono_nanos ())))
  | "IO.monoMsNow" -> Some (fun _ _ -> ok (nat (mono_nanos () / 1_000_000)))
  | "Std.Time.Timestamp.now" -> Some (fun _ _ ->
      let sec,nsec = realtime () in ok (obj 0 [|obj 0 [|nat sec; nat nsec|]|]))
  (* The platform. *)
  | "System.Platform.getTarget" -> constant (of_string (target ()))
  | "System.Platform.getIsOSX" -> constant (of_bool (on "darwin"))
  | "System.Platform.getIsLinux" -> constant (of_bool (on "linux"))
  | "System.Platform.getIsWindows" -> constant (of_bool Sys.win32)
  | "System.Platform.getIsEmscripten" -> constant (of_bool false)
  | "System.Platform.Internal.getHardwareConcurrency" -> constant (nat (Domain.recommended_domain_count ()))
  (* The build: Lean's version, and the defaults of Lean's shell. *)
  | "_private.Init.Meta.Defs.0.Lean.version.getMajor" -> constant (nat version.(0))
  | "_private.Init.Meta.Defs.0.Lean.version.getMinor" -> constant (nat version.(1))
  | "_private.Init.Meta.Defs.0.Lean.version.getPatch" -> constant (nat version.(2))
  | "Lean.version.getIsRelease" -> constant (of_bool true)
  | "Lean.version.getSpecialDesc" -> constant (of_string "")
  | "_private.Lean.DocString.Links.0.Lean.getManualRoot" -> Some (fun _ _ ->
      ok (of_string (Option.value (Ir_environment.get "LEAN_MANUAL_ROOT")
                 ~default:("https://lean-lang.org/doc/reference/" ^ Compact.version ^ "/"))))
  | "_private.Lean.Shell.0.Lean.Internal.getBuildType" -> constant (of_string "Release")
  | "_private.Lean.Shell.0.Lean.Internal.getDefaultMaxMemory"
  | "_private.Lean.Shell.0.Lean.Internal.getDefaultMaxHeartbeat" -> constant (nat 0)
  | "_private.Lean.Shell.0.Lean.Internal.getDefaultVerbose" -> constant (of_bool true)
  | "_private.Lean.Shell.0.Lean.Internal.getBelieverTrustLevel" -> constant (nat 1024)
  | "_private.Lean.Shell.0.Lean.Internal.getOptionOverrides" ->
      Some (fun ctx _ -> ok (ctx.call "Lean.Options.empty" []))
  | "_private.Lean.Shell.0.Lean.Internal.isDebug"
  | "_private.Lean.Shell.0.Lean.Internal.hasAddressSanitizer"
  | "Lean.Internal.hasLLVMBackend" | "Lean.Internal.isStage0" -> constant (of_bool false)
  | "_private.Lean.Shell.0.Lean.Internal.isMultiThread" -> constant (of_bool true)
  | "Lean.maxSmallNatFn" -> constant (of_z (Z.pred (Z.shift_left Z.one 63)))
  | "Lean.getGithash" -> constant (of_string Compact.commit)
  (* The libraries Lean's runtime links, as Lean 4.37 reports them:
     libuv 1.53.0, and OpenSSL 4.1.0 on Linux and 4.1.1 on macOS. *)
  | "Lean.libUVVersionFn" -> constant (nat 0x013500)
  | "Lean.openSSLVersionFn" | "Lean.openSSLLinkedVersionFn" ->
      constant (nat (if on "linux" then 0x40100000 else 0x40100010))
  | "Std.Net.IPv4Addr.toString" -> Some (fun _ -> function
      | [a] -> ok (of_string (String.concat "." (List.map string_of_int (Array.to_list (words name a)))))
      | _ -> None)
  | "Std.Net.IPv4Addr.ofString" -> Some (fun _ -> function
      | [s] -> ok (match ipv4_of_string (to_string s) with Some o -> address o | None -> none) | _ -> None)
  | "Std.Net.IPv6Addr.toString" -> Some (fun _ -> function
      | [a] -> ok (of_string (ipv6_to_string (words name a))) | _ -> None)
  (* Lean 4.37 rejects a zone suffix, which IPv6Addr has no room for. *)
  | "Std.Net.IPv6Addr.ofString" -> Some (fun _ -> function
      | [s] -> let s = to_string s in
          ok (match if String.contains s '%' then None else ipv6_of_string s with
            | Some w -> address w | None -> none)
      | _ -> None)
  (* Values are immutable, so a deep copy is the value itself. *)
  | "Runtime.deepCopy" -> Some (fun _ -> function
      | [a] -> ok (result (fun () -> a)) | _ -> None)
  (* ST.Internal.Void.mk discards its argument (lean_void_mk). *)
  | "ST.Internal.Void.mk" -> Some (fun _ -> function [_] -> ok unit | _ -> None)
  (* timeit reports on the current standard error stream. *)
  | "timeit" -> Some (fun ctx -> function
      | [msg;f] ->
          let msg = to_string msg in
          let start = mono_nanos () in
          let r = ctx.apply f [unit] in
          let seconds = float_of_int (mono_nanos () - start) /. 1e9 in
          report ctx (msg ^ " " ^ Ir_profile.elapsed seconds ^ "\n");
          ok r
      | _ -> None)
  | "allocprof" -> then_call (fun ctx -> function [_;f] -> ctx.apply f [unit] | _ -> fail "allocprof")
  | "Lean.displayCumulativeProfilingTimes" -> Some (fun _ _ -> Ir_profile.display (); ok unit)
  (* Debugging and profiling run the computation they wrap. *)
  | "dbgTrace" -> then_call (fun ctx -> function
      | [msg;f] -> prerr_endline (to_string msg); ctx.apply f [unit] | _ -> fail "dbgTrace")
  | "dbgSleep" -> then_call (fun ctx -> function
      | [ms;f] -> Unix.sleepf (Z.to_float (to_z ms) /. 1000.); ctx.apply f [unit]
      | _ -> fail "dbgSleep")
  | "dbgStackTrace" -> then_call (fun ctx -> function [f] -> ctx.apply f [unit] | _ -> fail "dbgStackTrace")
  | "dbgTraceIfShared" -> then_call (fun _ -> function [_;a] -> a | _ -> fail "dbgTraceIfShared")
  | "Lean.profileit" -> then_call (Ir_profile.run report)
  | "Runtime.hold" -> constant unit
  | _ -> None
