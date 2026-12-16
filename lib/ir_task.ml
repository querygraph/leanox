(* Lean's tasks, promises and locks on OxCaml domains.

   A task is a cell that is filled once. A spawned task fills it by
   running a job on the pool, a promise when it is resolved, and map and
   bind by continuations on the cells they wait for: one abstraction for
   all of them.

   Pool workers run each job as a fiber. A job that waits for an
   unfinished task suspends with an effect; the worker takes other work,
   and the fiber resumes once the task finishes, on the domain it began
   on, whose machine it uses. So waiting never holds a domain, and the
   pool needs no extra threads to avoid deadlock. Outside the pool, on
   the main domain and in dedicated tasks, a wait blocks.

   Locks and condition variables wait the same way, on cells, so a fiber
   that holds a lock while it waits never stops another fiber of its
   domain from waiting for that lock. *)
open Ir_value

[@@@alert "-unsafe_multidomain"]
[@@@alert "-unsafe_effects"]

type outcome = Pending | Done of value | Failed of exn

type cell = {
  outcome : outcome Atomic.t;
  lock : Mutex.t;
  call : Ir_task_call.t;
  (* Run once the cell is filled, in the order registered. *)
  mutable continuations : (unit -> unit) list;
  canceled : bool Atomic.t;
  (* Lean's TaskState: waiting 0, running 1, finished 2. *)
  state : int Atomic.t;
}

type promise = { result : cell }

type foreign += Task of cell | Promise of promise

let the_promise v = match to_foreign v with
  | Promise p -> p
  | _ -> fail "expected a promise, found a %s" (kind v)

(* A job inherits the call that created it, even if its dependency is
   later filled on a different domain. A fiber restores [current] on resume. *)
let current : cell option Domain.DLS.key = Domain.DLS.new_key (fun () -> None)

let call () = match Domain.DLS.get current with
  | Some c -> c.call
  | None -> Ir_task_call.caller ()

let cell () =
  {outcome=Atomic.make Pending;lock=Mutex.create ();call=call ();
   continuations=[];canceled=Atomic.make false;state=Atomic.make 0}

let pending c = match Atomic.get c.outcome with Pending -> true | _ -> false

let fill c outcome =
  Mutex.lock c.lock;
  let first = pending c in
  let run = if first then begin
      Atomic.set c.outcome outcome; Atomic.set c.state 2;
      let k = List.rev c.continuations in c.continuations <- []; k
    end else [] in
  Mutex.unlock c.lock;
  List.iter (fun k -> k ()) run

let finished v = let c = cell () in fill c (Done v); c

(* Run k once c is filled: now, if it already is. *)
let on_fill c k =
  Mutex.lock c.lock;
  if pending c then begin
    c.continuations <- k :: c.continuations; Mutex.unlock c.lock
  end else begin Mutex.unlock c.lock; k () end

(* The pool: fresh jobs for any worker, and for each worker the fibers
   that resume on it. *)
type _ Effect.t += Await : cell -> unit Effect.t

let workers = max 1 (Parallel.capacity - 1)

(* Dropped promises. Lean resolves a promise to none when its last
   reference goes; here the collector tells. Unresolved promises are held
   weakly. When everything that runs is waiting (some wait is on an
   unfilled cell and no worker has a job), a dropped promise may be what
   they wait for, so a full collection runs and every promise it
   reclaimed resolves to none. Collections are spaced so they take at most
   a tenth of the time; one put off runs later on the collector's domain,
   so a program that is stuck always gets one. *)
let busy = Atomic.make 0
let waiting = Atomic.make 0
(* Jobs in the queues. A job counts as busy before it leaves its queue,
   and a waiter stops counting only once its job is queued again, so
   the three never all read as stuck while work remains. *)
let queued = Atomic.make 0
let promises : (promise Weak.t * cell) list ref = ref []
(* Resolved entries leave at each collection, and whenever the table has
   doubled since it was last pruned. *)
let pruned = ref 0 and entries = ref 0
let promises_lock = Mutex.create ()

let stuck () = Atomic.get busy = 0 && Atomic.get queued = 0 && Atomic.get waiting > 0

(* Resolve the promises the collector reclaimed; say whether there were any. *)
let sweep () =
  let dropped = Mutex.protect promises_lock (fun () ->
    let live,dropped = List.partition (fun (w,c) -> Weak.check w 0)
        (List.filter (fun (_,c) -> pending c) !promises) in
    promises := live; entries := List.length live; pruned := !entries; dropped) in
  List.iter (fun (_,c) -> fill c (Done unit)) dropped;
  dropped <> []

let minors = Atomic.make 0 and majors = Atomic.make 0

(* A dropped promise is usually young, so a minor collection comes first. *)
let collect ~full =
  Gc.minor (); Atomic.incr minors;
  if not (sweep ()) && full then (Gc.full_major (); Atomic.incr majors; ignore (sweep ()))

let requested = ref false and earliest = ref 0.
let collector_lock = Mutex.create () and collector_wake = Condition.create ()
(* Started by the first request, from whichever domain makes it. *)
let collector_started = Atomic.make false
let collector () = (Domain.spawn [@alert "-do_not_spawn_domains"]) (fun () ->
  while true do
    Mutex.lock collector_lock;
    while not !requested do Condition.wait collector_wake collector_lock done;
    requested := false;
    Mutex.unlock collector_lock;
    if stuck () then collect ~full:false;
    let pause = !earliest -. Unix.gettimeofday () in
    if pause > 0. then Unix.sleepf pause;
    if stuck () then begin
      let t = Unix.gettimeofday () in
      collect ~full:true;
      let now = Unix.gettimeofday () in
      earliest := now +. 9. *. (now -. t)
    end
  done)

let request_collection () =
  if stuck () then begin
    if not (Atomic.exchange collector_started true) then ignore (collector ());
    Mutex.protect collector_lock (fun () -> requested := true; Condition.signal collector_wake)
  end
let lock = Mutex.create ()
let work = Condition.create ()
let fresh : (unit -> unit) Queue.t = Queue.create ()
let resumes = Array.init workers (fun _ -> Queue.create ())
let started = Atomic.make false

(* Which worker this domain is. *)
let worker : int option Domain.DLS.key = Domain.DLS.new_key (fun () -> None)

(* Kernel heartbeats belong to this job. Restore its count when
   resuming a fiber, even if other jobs ran on this domain meanwhile. *)
let ticks = Domain.DLS.new_key (fun () -> 0)
let kernel_ticks () = Domain.DLS.get ticks
let set_kernel_ticks n = Domain.DLS.set ticks n

(* Any sleeper can take a fresh job. Only the original worker can
   resume a fiber, so a signal to an arbitrary worker would lose it. *)
type destination = Fresh | Resume of int

let push destination job =
  Mutex.protect lock (fun () ->
    Atomic.incr queued;
    match destination with
    | Fresh -> Queue.push job fresh; Condition.signal work
    | Resume i -> Queue.push job resumes.(i); Condition.broadcast work)

let take queue = Atomic.incr busy; Atomic.decr queued; Queue.pop queue

let rec next i =
  if not (Queue.is_empty resumes.(i)) then take resumes.(i)
  else if not (Queue.is_empty fresh) then take fresh
  else (Condition.wait work lock; next i)

(* A job runs as a fiber; when it awaits an unfinished cell, the rest of
   it waits on that cell and comes back to this worker. *)
let fiber i job =
  Effect.Deep.match_with job () {
    retc = Fun.id;
    exnc = raise;
    effc = fun (type a) (e : a Effect.t) -> match e with
      | Await c -> Some (fun (k : (a,unit) Effect.Deep.continuation) ->
          let task = Domain.DLS.get current and used = kernel_ticks () in
          Atomic.incr waiting;
          on_fill c (fun () ->
            push (Resume i) (fun () ->
              Domain.DLS.set current task;
              set_kernel_ticks used;
              Effect.Deep.continue k ());
            Atomic.decr waiting))
      | _ -> None }

let start () =
  if not (Atomic.exchange started true) then
    for i = 0 to workers - 1 do
      let spawn = (Domain.spawn [@alert "-do_not_spawn_domains"]) in
      ignore (spawn (fun () ->
        Domain.DLS.set worker (Some i);
        while true do
          Mutex.lock lock;
          let job = next i in
          Mutex.unlock lock;
          fiber i job;
          Atomic.decr busy;
          request_collection ()
        done))
    done

(* Run body as the job that fills c. Every priority shares the pool, so a
   dedicated task that blocks in the system holds one worker. *)
let submit c body =
  let job () =
    Domain.DLS.set current (Some c);
    set_kernel_ticks 0;
    Atomic.set c.state 1;
    (* Lean code never fails a task: its errors are values. An exception
       is LeanOx's, and whoever waits may never look, so say it here. *)
    let outcome = match body () with
      | v -> Done v
      | exception e ->
          if Ir_task_call.failed c.call e then
            Printf.eprintf "LeanOx: a task failed: %s\n%s%!" (Printexc.to_string e)
              (Printexc.get_backtrace ());
          Failed e in
    Domain.DLS.set current None;
    fill c outcome in
  start (); push Fresh job

(* End the wait while the filler still counts as busy. Otherwise the
   collector sees an idle pool between a signal and the caller waking.
   A host failure can also end this wait, even if c never fills. *)
let block owner c =
  let counted = Atomic.make true in
  let finish () = if Atomic.exchange counted false then Atomic.decr waiting in
  Atomic.incr waiting;
  on_fill c (fun () -> finish (); Ir_task_call.wake owner);
  request_collection ();
  try Ir_task_call.wait owner (fun () -> pending c)
  with e -> finish (); raise e

let rec get c =
  match Atomic.get c.outcome with
  | Done v -> v
  | Failed e -> raise e
  | Pending ->
      let owner = call () in
      if Domain.DLS.get worker <> None then begin
        Ir_task_call.check owner;
        Effect.perform (Await c)
      end else block owner c;
      get c

let task v =
  (* A task the compiled code built as Task.pure's constructor. *)
  if is_ctor v then finished (field v 0)
  else match to_foreign v with
    | Task c -> c
    | _ -> fail "expected a task, found a %s" (kind v)

(* A cell filled by f applied to t's value, on the pool. *)
let after (ctx:context) t f =
  let c = cell () in
  on_fill t (fun () -> submit c (fun () -> f (ctx.local ()) (get t)));
  c

(* A cell filled as the task that f returns for t's value is. *)
let chain (ctx:context) t f =
  let c = cell () and step = cell () in
  on_fill t (fun () ->
    submit step (fun () -> f (ctx.local ()) (get t));
    on_fill step (fun () ->
      match Atomic.get step.outcome with
      | Done v -> let w = task v in on_fill w (fun () -> fill c (Atomic.get w.outcome))
      | outcome -> fill c outcome));
  c

(* A promise left unresolved when the collector reclaims it resolves its
   result to none, as Lean's does when its last reference goes. *)
let promise () =
  let p = {result=cell ()} in
  let w = Weak.create 1 in
  Weak.set w 0 (Some p);
  Mutex.protect promises_lock (fun () ->
    promises := (w,p.result) :: !promises;
    incr entries;
    if !entries > 2 * max 64 !pruned then begin
      promises := List.filter (fun (_,c) -> pending c) !promises;
      entries := List.length !promises; pruned := !entries
    end);
  p

(* Locks. A monitor guards some state; acquiring waits on a cell until
   the state admits the caller, and every release wakes the waiters to
   look again. *)
type monitor = {guard : Mutex.t; mutable sleepers : cell list}

let monitor () = {guard=Mutex.create ();sleepers=[]}

let rec acquire m take =
  Mutex.lock m.guard;
  if take () then Mutex.unlock m.guard
  else begin
    let c = cell () in
    m.sleepers <- c :: m.sleepers;
    Mutex.unlock m.guard;
    ignore (get c);
    acquire m take
  end

let attempt m take = Mutex.protect m.guard take

let release m change =
  Mutex.lock m.guard;
  change ();
  let woken = m.sleepers in
  m.sleepers <- [];
  Mutex.unlock m.guard;
  List.iter (fun c -> fill c (Done unit)) woken

(* Who holds a recursive lock: the task running, or else the domain. *)
type who = On_domain of int | In_task of cell
let me () = match Domain.DLS.get current with
  | Some c -> In_task c
  | None -> On_domain (Domain.self () :> int)
let same a b = match a,b with
  | On_domain x,On_domain y -> x = y
  | In_task x,In_task y -> x == y
  | _ -> false

type lock = {m : monitor; mutable held : bool}
type recursive = {r : monitor; mutable owner : who; mutable depth : int}
type shared = {s : monitor; mutable readers : int; mutable writing : bool}
type condvar = {c : monitor}
type foreign += Lock of lock | Recursive of recursive | Shared of shared | Condvar of condvar

let take_lock l () = not l.held && (l.held <- true; true)
let take_recursive r () =
  (r.depth = 0 || same r.owner (me ())) && (r.owner <- me (); r.depth <- r.depth + 1; true)
let take_read s () = not s.writing && (s.readers <- s.readers + 1; true)
let take_write s () = not s.writing && s.readers = 0 && (s.writing <- true; true)

(* Release the lock and sleep until notified, then take the lock again. *)
let wait cv l =
  let c = cell () in
  Mutex.protect cv.c.guard (fun () -> cv.c.sleepers <- c :: cv.c.sleepers);
  release l.m (fun () -> l.held <- false);
  ignore (get c);
  acquire l.m (take_lock l)

let notify_one cv =
  let woken = Mutex.protect cv.c.guard (fun () ->
    match List.rev cv.c.sleepers with
    | [] -> None
    | c :: rest -> cv.c.sleepers <- List.rev rest; Some c) in
  Option.iter (fun c -> fill c (Done unit)) woken

let resolve name : (context -> value list -> value option) option =
  let ok = Option.some in
  let bad () = fail "%s: unexpected arguments" name in
  (* The host object a lock or condition variable is. *)
  let host = function [v] -> to_foreign v | _ -> bad () in
  let unit_after f = Some (fun _ args -> f args; ok unit) in
  let flag f = Some (fun _ args -> ok (of_bool (f args))) in
  match name with
  | "Task.pure" -> Some (fun _ -> function [v] -> ok (of_foreign (Task (finished v))) | _ -> None)
  | "Task.get" | "IO.wait" -> Some (fun _ -> function [t] -> ok (get (task t)) | _ -> None)
  | "Task.spawn" -> Some (fun ctx -> function
      | [f;_] ->
          let c = cell () in
          submit c (fun () -> (ctx.local ()).apply f [unit]);
          ok (of_foreign (Task c))
      | _ -> None)
  | "BaseIO.asTask" -> Some (fun ctx -> function
      | [act;_] ->
          let c = cell () in
          submit c (fun () -> (ctx.local ()).apply act [unit]);
          ok (of_foreign (Task c))
      | _ -> None)
  | "Task.map" -> Some (fun ctx -> function
      | [f;t;_;_] ->
          ok (of_foreign (Task (after ctx (task t) (fun ctx v -> ctx.apply f [v]))))
      | _ -> None)
  | "BaseIO.mapTask" -> Some (fun ctx -> function
      | [f;t;_;_] ->
          ok (of_foreign (Task (after ctx (task t) (fun ctx v -> ctx.apply f [v;unit]))))
      | _ -> None)
  | "Task.bind" -> Some (fun ctx -> function
      | [t;f;_;_] ->
          ok (of_foreign (Task (chain ctx (task t) (fun ctx v -> ctx.apply f [v]))))
      | _ -> None)
  | "BaseIO.bindTask" -> Some (fun ctx -> function
      | [t;f;_;_] ->
          ok (of_foreign (Task (chain ctx (task t) (fun ctx v -> ctx.apply f [v;unit]))))
      | _ -> None)
  | "IO.waitAny" -> Some (fun _ -> function
      | [ts] ->
          let any = cell () in
          List.iter (fun t -> let t = task t in
                      on_fill t (fun () -> fill any (Atomic.get t.outcome))) (list_of name ts);
          ok (get any)
      | _ -> None)
  | "IO.cancel" -> unit_after (function [t] -> Atomic.set (task t).canceled true | _ -> bad ())
  | "IO.checkCanceled" -> flag (fun _ ->
      match Domain.DLS.get current with Some c -> Atomic.get c.canceled | None -> false)
  | "IO.getTaskState" -> Some (fun _ -> function
      | [t] -> ok (of_int (Atomic.get (task t).state)) | _ -> None)
  | "IO.Promise.new" -> Some (fun _ _ -> ok (of_foreign (Promise (promise ()))))
  | "IO.Promise.resolve" -> Some (fun _ -> function
      | [v;p] -> fill (the_promise p).result (Done (of_option (Some v))); ok unit
      | _ -> None)
  | "IO.Promise.result?" -> Some (fun _ -> function
      | [p] -> ok (of_foreign (Task (the_promise p).result)) | _ -> None)
  | "_private.Init.System.Promise.0.IO.Option.getOrBlock!" -> Some (fun _ -> function
      | [o] ->
          (match to_option o with
           | Some v -> ok v
           | None ->
               prerr_endline "PANIC: Promise dropped without being resolved";
               ok (get (cell ())))
      | _ -> None)
  | "Std.BaseMutex.new" -> Some (fun _ _ -> ok (of_foreign (Lock {m=monitor ();held=false})))
  | "Std.BaseMutex.lock" -> unit_after (fun a -> match host a with
      | Lock l -> acquire l.m (take_lock l) | _ -> bad ())
  | "Std.BaseMutex.tryLock" -> flag (fun a -> match host a with
      | Lock l -> attempt l.m (take_lock l) | _ -> bad ())
  | "Std.BaseMutex.unlock" -> unit_after (fun a -> match host a with
      | Lock l -> release l.m (fun () -> l.held <- false) | _ -> bad ())
  | "Std.BaseRecursiveMutex.new" -> Some (fun _ _ ->
      ok (of_foreign (Recursive {r=monitor ();owner=On_domain (-1);depth=0})))
  | "Std.BaseRecursiveMutex.lock" -> unit_after (fun a -> match host a with
      | Recursive r -> acquire r.r (take_recursive r) | _ -> bad ())
  | "Std.BaseRecursiveMutex.tryLock" -> flag (fun a -> match host a with
      | Recursive r -> attempt r.r (take_recursive r) | _ -> bad ())
  | "Std.BaseRecursiveMutex.unlock" -> unit_after (fun a -> match host a with
      | Recursive r -> release r.r (fun () -> r.depth <- r.depth - 1) | _ -> bad ())
  | "Std.BaseSharedMutex.new" -> Some (fun _ _ ->
      ok (of_foreign (Shared {s=monitor ();readers=0;writing=false})))
  | "Std.BaseSharedMutex.read" -> unit_after (fun a -> match host a with
      | Shared s -> acquire s.s (take_read s) | _ -> bad ())
  | "Std.BaseSharedMutex.tryRead" -> flag (fun a -> match host a with
      | Shared s -> attempt s.s (take_read s) | _ -> bad ())
  | "Std.BaseSharedMutex.write" -> unit_after (fun a -> match host a with
      | Shared s -> acquire s.s (take_write s) | _ -> bad ())
  | "Std.BaseSharedMutex.tryWrite" -> flag (fun a -> match host a with
      | Shared s -> attempt s.s (take_write s) | _ -> bad ())
  | "Std.BaseSharedMutex.unlockRead" -> unit_after (fun a -> match host a with
      | Shared s -> release s.s (fun () -> s.readers <- s.readers - 1) | _ -> bad ())
  | "Std.BaseSharedMutex.unlockWrite" -> unit_after (fun a -> match host a with
      | Shared s -> release s.s (fun () -> s.writing <- false) | _ -> bad ())
  | "Std.Condvar.new" -> Some (fun _ _ -> ok (of_foreign (Condvar {c=monitor ()})))
  | "Std.Condvar.wait" -> unit_after (function
      | [cv;l] ->
          (match to_foreign cv,to_foreign l with
           | Condvar cv,Lock l -> wait cv l
           | _ -> bad ())
      | _ -> bad ())
  | "Std.Condvar.notifyOne" -> unit_after (fun a -> match host a with
      | Condvar cv -> notify_one cv | _ -> bad ())
  | "Std.Condvar.notifyAll" -> unit_after (fun a -> match host a with
      | Condvar cv -> release cv.c ignore | _ -> bad ())
  | _ -> None
let () = at_exit (fun () -> if Sys.getenv_opt "LEANOX_GC_TRACE" <> None then
  Printf.eprintf "collections: %d minor, %d full\n%!" (Atomic.get minors) (Atomic.get majors))
