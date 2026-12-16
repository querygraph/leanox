(* Lean's event loop (Std.Internal.UV, libuv in Lean's runtime) on one
   OxCaml domain. The loop waits in select on the descriptors that have
   watchers and on a pipe that wakes it, with the nearest timer deadline
   as its timeout. Its callbacks only fill task cells, so Lean code never
   runs on the loop domain: it waits on the promises the loop resolves,
   on the task pool. *)
[@@@alert "-unsafe_multidomain"]

(* The loop's state, under one lock. Alarms are ordered by deadline and
   a sequence number; watchers fire once. *)
type alarm = Z.t * Z.t
module Alarms = Map.Make (struct
  type t = alarm
  let compare (a,i) (b,j) =
    let c = Z.compare a b in if c = 0 then Z.compare i j else c
end)

let lock = Mutex.create ()
let alarms = ref Alarms.empty
let sequence = ref Z.zero
let readers : (Unix.file_descr * (unit -> unit)) list ref = ref []
let writers : (Unix.file_descr * (unit -> unit)) list ref = ref []
(* The pipe that wakes the loop exists before the loop does. *)
let wake : (Unix.file_descr * Unix.file_descr) option Atomic.t = Atomic.make None
let starting = Mutex.create ()

(* Writers may hold a socket or timer lock needed by a callback.
   A full pipe already guarantees a wakeup. Never wait for space. *)
let byte = Bytes.make 1 'x'
let poke () = match Atomic.get wake with
  | None -> ()
  | Some (_,w) ->
      try ignore (Ir_os.retry (fun () -> Unix.single_write w byte 0 1))
      with Unix.Unix_error ((Unix.EAGAIN | Unix.EWOULDBLOCK),_,_) -> ()

let now () = Z.of_int (Ir_os.mono_nanos ())

let poll = Ir_poll.create ()
let configure ~measure ~block_sigprof =
  if Ir_poll.enable poll ~measure ~block_sigprof then poke ()

(* Keep UInt64 milliseconds exact, even after conversion to nanoseconds.
   Only the OS wait is bounded. Recheck distant deadlines each day. *)
let timeout () = match Alarms.min_binding_opt !alarms with
  | None -> -1.
  | Some ((deadline,_),_) ->
      Float.min 86400. (Float.max 0. (Z.to_float (Z.sub deadline (now ())) /. 1e9))

let take_due () =
  match Alarms.min_binding_opt !alarms with
  | None -> Alarms.empty
  | Some ((first,_),_) ->
      let time = now () in
      if Z.gt first time then Alarms.empty else
      (* All sequence numbers are positive. This cuts after every
         alarm due now, before the first possible alarm one ns later. *)
      let due,_,later = Alarms.split (Z.succ time,Z.zero) !alarms in
      alarms := later;
      due

let run_loop r () =
  Unix.set_nonblock r;
  let scratch = Bytes.create 64 in
  while true do
    let timeout,rd,wr = Mutex.protect lock (fun () ->
      timeout (),!readers,!writers) in
    let rd,wr,_ =
      (* A cancelled UDP watch may own the last reference to its socket.
         Keep both snapshots alive until select has released the fds. *)
      try
        let reads = r :: List.map fst rd and writes = List.map fst wr in
        let result = Ir_poll.select poll reads writes timeout in
        ignore (Sys.opaque_identity rd);
        ignore (Sys.opaque_identity wr);
        result
      with Unix.Unix_error (Unix.EINTR,_,_) -> [],[],[] in
    if List.mem r rd then
      (try while Unix.read r scratch 0 64 > 0 do () done with Unix.Unix_error _ -> ());
    let due,reads,writes = Mutex.protect lock (fun () ->
      let take ready watchers =
        let fire,keep = List.partition (fun (fd,_) -> List.mem fd ready) !watchers in
        watchers := keep; List.map snd fire in
      take_due (),take rd readers,take wr writers) in
    Alarms.iter (fun _ fire -> fire ()) due;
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

let deadline (time,_) = time

(* Give the callback the same key the caller uses to disarm it. *)
let at deadline f =
  start ();
  let key,earlier = Mutex.protect lock (fun () ->
    let earlier = match Alarms.min_binding_opt !alarms with
      | None -> true
      | Some ((first,_),_) -> Z.lt deadline first in
    sequence := Z.succ !sequence;
    let key = deadline,!sequence in
    alarms := Alarms.add key (fun () -> f key) !alarms;
    key,earlier) in
  if earlier then poke ();
  key

let disarm key = Mutex.protect lock (fun () -> alarms := Alarms.remove key !alarms)

let watch list fd f =
  start ();
  Mutex.protect lock (fun () -> list := (fd,f) :: !list);
  poke ()

let watch_read = watch readers
let watch_write = watch writers

let cancel_read fd =
  Mutex.protect lock (fun () -> readers := List.filter (fun (d,_) -> d <> fd) !readers);
  poke ()
