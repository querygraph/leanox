(* Lean's event loop (Std.Internal.UV, libuv in Lean's runtime) on one
   OxCaml domain. The loop waits in select on the descriptors that have
   watchers and on a pipe that wakes it, with the nearest timer deadline
   as its timeout. Its callbacks only fill task cells, so Lean code never
   runs on the loop domain: it waits on the promises the loop resolves,
   on the task pool. *)
[@@@alert "-unsafe_multidomain"]

module Alarms = Ir_alarms
type alarm = Alarms.alarm
let deadline = Alarms.deadline

(* Count logical operations, independently of how often they enter the
   poll queues. This also covers callbacks detached for dispatch, idle
   repeating handles and work on the blocking pool. The internal wakeup
   pipes and the workers themselves are never counted. *)
external activate : unit -> unit = "leanox_loop_activate" [@@noalloc]
external deactivate : unit -> unit = "leanox_loop_deactivate" [@@noalloc]
external alive : unit -> bool = "leanox_loop_alive" [@@noalloc]

let lock = Mutex.create ()
let alarms = Alarms.create ()
let readers : (Unix.file_descr * (unit -> unit)) list ref = ref []
let writers : (Unix.file_descr * (unit -> unit)) list ref = ref []
(* The pipe that wakes the loop exists before the loop does. *)
let wake : (Unix.file_descr * Unix.file_descr) option Atomic.t = Atomic.make None
let starting = Mutex.create ()

(* Publish the intent to sleep before reading any queue. Only the first
   producer needs to write. Work arriving during dispatch is visible to
   the next snapshot. A writer may hold a lock needed by a callback, so
   never wait for space. A full pipe already guarantees a wakeup. *)
let sleeping = Atomic.make_contended false
external notify : Unix.file_descr -> unit = "leanox_loop_notify" [@@noalloc]
external drain : Unix.file_descr -> unit = "leanox_loop_drain" [@@noalloc]

let poke () =
  if Atomic.compare_and_set sleeping true false then
    match Atomic.get wake with None -> () | Some (_,w) -> notify w

let now () = Z.of_int (Ir_os.mono_nanos ())

let poll = Ir_poll.create ()
let configure ~measure ~block_sigprof =
  if Ir_poll.enable poll ~measure ~block_sigprof then poke ()

(* Keep UInt64 milliseconds exact, even after conversion to nanoseconds.
   Only the OS wait is bounded. Recheck distant deadlines each day. *)
let timeout () = match Alarms.first alarms with
  | None -> -1.
  | Some a ->
      Float.min 86400. (Float.max 0. (Z.to_float (Z.sub (deadline a) (now ())) /. 1e9))

let run_loop r () =
  Unix.set_nonblock r;
  while true do
    Atomic.set sleeping true;
    let timeout = timeout () in
    let rd,wr = Mutex.protect lock (fun () -> !readers,!writers) in
    let rd,wr,_ =
      if timeout = 0. && rd = [] && wr = [] then [],[],[] else
      (* A canceled read or write may own the last reference to its socket.
         Keep both snapshots alive until select has released the fds. *)
      try
        let reads = r :: List.map fst rd and writes = List.map fst wr in
        let result = Ir_poll.select poll reads writes timeout in
        ignore (Sys.opaque_identity rd);
        ignore (Sys.opaque_identity wr);
        result
      with Unix.Unix_error (Unix.EINTR,_,_) -> [],[],[] in
    Atomic.set sleeping false;
    if List.mem r rd then drain r;
    let due = Alarms.due alarms (now ()) in
    let reads,writes = Mutex.protect lock (fun () ->
      let take ready watchers =
        let fire,keep = List.partition (fun (fd,_) -> List.mem fd ready) !watchers in
        watchers := keep; List.map snd fire in
      take rd readers,take wr writers) in
    List.iter Alarms.fire due;
    List.iter (fun fire -> fire ()) reads;
    List.iter (fun fire -> fire ()) writes
  done

let start () =
  if Atomic.get wake = None then
    Mutex.protect starting (fun () ->
      if Atomic.get wake = None then begin
        let r,w = Unix.pipe ~cloexec:true () in
        Unix.set_nonblock w;
        Atomic.set wake (Some (r,w));
        (* A write to a closed peer reports EPIPE instead of ending the
           process, as in Lean's runtime. *)
        Sys.set_signal Sys.sigpipe Sys.Signal_ignore;
        ignore ((Domain.spawn [@alert "-do_not_spawn_domains"]) (run_loop r))
      end)

let at ?replace time f =
  start ();
  let key,earlier = Alarms.schedule alarms ?replace time f in
  if earlier then poke ();
  key

let disarm key = Alarms.remove alarms key

let watch list fd f =
  start ();
  Mutex.protect lock (fun () -> list := (fd,f) :: !list);
  poke ()

let watch_read = watch readers
let watch_write = watch writers

(* Withdraw the write watchers of [fd] and return them, to be run. *)
let take_writes fd =
  let fire = Mutex.protect lock (fun () ->
    let fire,keep = List.partition (fun (d,_) -> d = fd) !writers in
    writers := keep; List.map snd fire) in
  poke (); fire

let cancel_read fd =
  Mutex.protect lock (fun () -> readers := List.filter (fun (d,_) -> d <> fd) !readers);
  poke ()
