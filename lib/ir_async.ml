(* Lean's event loop (Std.Internal.UV, libuv in Lean's runtime) on one
   OxCaml domain. The loop waits in select on the descriptors that have
   watchers and on a pipe that wakes it, with the nearest timer deadline
   as its timeout. Its callbacks only fill task cells, so Lean code never
   runs on the loop domain: it waits on the promises the loop resolves,
   on the task pool. *)
[@@@alert "-unsafe_multidomain"]
open Ir_value

let ok = Option.some

(* The loop's state, under one lock. Alarms are ordered by deadline and
   a sequence number; watchers fire once. *)
module Alarms = Map.Make (struct
  type t = int * int
  let compare (a,b) (c,d) = if a <> c then Int.compare a c else Int.compare b d
end)

let lock = Mutex.create ()
let alarms = ref Alarms.empty
let sequence = ref 0
let readers : (Unix.file_descr * (unit -> unit)) list ref = ref []
let writers : (Unix.file_descr * (unit -> unit)) list ref = ref []
(* The pipe that wakes the loop exists before the loop does. *)
let wake : (Unix.file_descr * Unix.file_descr) option Atomic.t = Atomic.make None
let starting = Mutex.create ()

let poke () = match Atomic.get wake with
  | Some (_,w) -> (try ignore (Unix.single_write w (Bytes.make 1 'x') 0 1) with Unix.Unix_error _ -> ())
  | None -> ()

let run_loop r () =
  Unix.set_nonblock r;
  let scratch = Bytes.create 64 in
  while true do
    let timeout,rd,wr = Mutex.protect lock (fun () ->
      let timeout = match Alarms.min_binding_opt !alarms with
        | Some ((deadline,_),_) -> max 0. (float_of_int (deadline - Ir_os.mono_nanos ()) /. 1e9)
        | None -> -1. in
      timeout,List.map fst !readers,List.map fst !writers) in
    let rd,wr,_ =
      try Unix.select (r :: rd) wr [] timeout
      with Unix.Unix_error (Unix.EINTR,_,_) -> [],[],[] in
    if List.mem r rd then
      (try while Unix.read r scratch 0 64 > 0 do () done with Unix.Unix_error _ -> ());
    let due = Mutex.protect lock (fun () ->
      let now = Ir_os.mono_nanos () in
      let due,later = Alarms.partition (fun (d,_) _ -> d <= now) !alarms in
      alarms := later;
      let take ready watchers =
        let fire,keep = List.partition (fun (fd,_) -> List.mem fd ready) !watchers in
        watchers := keep; List.map snd fire in
      List.map snd (Alarms.bindings due) @ take rd readers @ take wr writers) in
    List.iter (fun f -> f ()) due
  done

let start () =
  if Atomic.get wake = None then
    Mutex.protect starting (fun () ->
      if Atomic.get wake = None then begin
        let r,w = Unix.pipe ~cloexec:true () in
        Atomic.set wake (Some (r,w));
        ignore ((Domain.spawn [@alert "-do_not_spawn_domains"]) (run_loop r))
      end)

(* Run f once, [ms] milliseconds from now; the key cancels it. *)
let at ms f =
  start ();
  let key = Mutex.protect lock (fun () ->
    incr sequence;
    let key = (Ir_os.mono_nanos () + ms * 1_000_000,!sequence) in
    alarms := Alarms.add key f !alarms; key) in
  poke (); key
let disarm key = Mutex.protect lock (fun () -> alarms := Alarms.remove key !alarms)

(* Timers. A timer is initial, running or finished; [promise] is what
   the last call to next returned, unless the timer dropped it. *)
type phase = Initial | Running | Finished
type timer = {
  ms : int;
  repeating : bool;
  mutable phase : phase;
  mutable promise : Ir_task.promise option;
  mutable alarm : (int * int) option;
}
type foreign += Timer of timer

let timers = Mutex.create ()
let resolved = Ir_task.(fun p -> fill p.result (Done (obj 1 [|unit|])))

let rec arm t =
  t.alarm <- Some (at t.ms (fun () -> fire t))
and fire t =
  let p = Mutex.protect timers (fun () ->
    t.alarm <- None;
    let p = t.promise in
    if t.repeating then arm t else t.phase <- Finished;
    p) in
  Option.iter resolved p

let stop_alarm t = Option.iter disarm t.alarm; t.alarm <- None

(* A repeating timer's first tick, the 0th multiple of its period, is
   resolved by the loop like every other. *)
let next t =
  let fresh () = let p = Ir_task.promise () in t.promise <- Some p; p in
  Mutex.protect timers (fun () ->
    match t.phase,t.repeating,t.promise with
    | Initial,false,_ -> t.phase <- Running; arm t; fresh ()
    | Initial,true,_ ->
        t.phase <- Running;
        let p = fresh () in
        ignore (at 0 (fun () -> resolved p));
        arm t; p
    | Running,true,Some p when Ir_task.pending p.result -> p
    | Running,_,None | Running,true,_ -> fresh ()
    | Running,false,Some p | Finished,_,Some p -> p
    | Finished,_,None -> Ir_task.promise ())

let reset t = Mutex.protect timers (fun () ->
  if t.phase = Running then (stop_alarm t; arm t))
let stop t = Mutex.protect timers (fun () ->
  if t.phase = Running then (stop_alarm t; t.phase <- Finished; t.promise <- None))
let cancel t = Mutex.protect timers (fun () ->
  if t.phase = Running then begin
    t.promise <- None;
    if not t.repeating then (stop_alarm t; t.phase <- Initial)
  end)

let resolve name : (context -> value list -> value option) option =
  let timer = function [Foreign (Timer t)] -> t | _ -> fail "%s: expected a timer" name in
  let io f = Some (fun _ args -> ok (Ir_os.result (fun () -> f args))) in
  match name with
  | "Std.Internal.UV.Timer.mk" -> io (function
      | [Int ms;Int r] ->
          Foreign (Timer {ms=Z.to_int ms;repeating=not (Z.equal r Z.zero);phase=Initial;promise=None;alarm=None})
      | _ -> fail "%s: unexpected arguments" name)
  | "Std.Internal.UV.Timer.next" -> io (fun a -> Foreign (Ir_task.Promise (next (timer a))))
  | "Std.Internal.UV.Timer.reset" -> io (fun a -> reset (timer a); unit)
  | "Std.Internal.UV.Timer.stop" -> io (fun a -> stop (timer a); unit)
  | "Std.Internal.UV.Timer.cancel" -> io (fun a -> cancel (timer a); unit)
  | _ -> None
