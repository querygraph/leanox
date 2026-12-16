(* Lean's tasks and promises on OxCaml domains.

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

module Cell = Ir_task_cell

type outcome = Done of value | Failed of exn
type cell = {
  state : outcome Cell.t;
  call : Ir_task_call.t;
  canceled : bool Atomic.t;
}

type promise = { result : cell }

type foreign += Task of cell | Promise of promise

let the_promise v = match to_foreign v with
  | Promise p -> p
  | _ -> fail "expected a promise, found a %s" (kind v)

(* A job inherits the call that created it, even if its dependency is
   later filled on a different domain. A fiber restores [current] on resume. *)
let current : cell option Domain.DLS.key = Domain.DLS.new_key (fun () -> None)
let current_task () = Domain.DLS.get current

let call () = match current_task () with
  | Some c -> c.call
  | None -> Ir_task_call.caller ()

let cell () = {state=Cell.create (); call=call (); canceled=Atomic.make false}
let pending c = Cell.pending c.state
let fill c outcome = Cell.fill c.state outcome
let on_fill c k = Cell.on_fill c.state k
let finished v = let c = cell () in fill c (Done v); c
let unwrap = function Done v -> v | Failed e -> raise e

let task_state c = match Cell.read c.state with
  | Pending (Waiting, _) -> 0
  | Pending (Running, _) -> 1
  | Finished _ -> 2

type _ Effect.t += Await : cell -> unit Effect.t
let workers = Ir_task_pool.size

(* Dropped promises. Lean resolves a promise to none when its last
   reference goes; here the collector tells. Unresolved promises are held
   weakly. When everything that runs is waiting (some wait is on an
   unfilled cell and no worker has a job), a dropped promise may be what
   they wait for, so a full collection runs and every promise it
   reclaimed resolves to none. Collections are spaced so they take at most
   a tenth of the time; one put off runs later on the collector's domain,
   so a program that is stuck always gets one. *)
let waiting = Atomic.make 0
let promises : (promise Weak.t * cell) list ref = ref []
(* Resolved entries leave at each collection, and whenever the table has
   doubled since it was last pruned. *)
let pruned = ref 0 and entries = ref 0
let promises_lock = Mutex.create ()

let stuck () = Ir_task_pool.idle () && Atomic.get waiting > 0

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

(* Kernel heartbeats belong to this job. Restore its count when
   resuming a fiber, even if other jobs ran on this domain meanwhile. *)
let ticks = Domain.DLS.new_key (fun () -> 0)
let kernel_ticks () = Domain.DLS.get ticks
let set_kernel_ticks n = Domain.DLS.set ticks n

(* A job runs as a fiber; when it awaits an unfinished cell, the rest of
   it waits on that cell and comes back to this worker. *)
let fiber worker job =
  Effect.Deep.match_with job () {
    retc = Fun.id;
    exnc = raise;
    effc = fun (type a) (e : a Effect.t) -> match e with
      | Await c -> Some (fun (k : (a,unit) Effect.Deep.continuation) ->
          let task = current_task () and used = kernel_ticks () in
          Atomic.incr waiting;
          on_fill c (fun _ ->
            Ir_task_pool.resume worker (fun () ->
              Domain.DLS.set current task;
              set_kernel_ticks used;
              Effect.Deep.continue k ());
            Atomic.decr waiting))
      | _ -> None }

(* Run body as the job that fills c. Every priority shares the pool, so a
   dedicated task that blocks in the system holds one worker. *)
let submit c body =
  let job () =
    Domain.DLS.set current (Some c);
    set_kernel_ticks 0;
    Cell.start c.state;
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
  Ir_task_pool.start ~fiber ~on_idle:request_collection;
  Ir_task_pool.submit job

(* End the wait while the filler still counts as busy. Otherwise the
   collector sees an idle pool between a signal and the caller waking.
   A host failure can also end this wait, even if c never fills. *)
let block owner c =
  let counted = Atomic.make true in
  let finish () = if Atomic.exchange counted false then Atomic.decr waiting in
  Atomic.incr waiting;
  on_fill c (fun _ -> finish (); Ir_task_call.wake owner);
  request_collection ();
  try Ir_task_call.wait owner (fun () -> pending c)
  with e -> finish (); raise e

let rec get c =
  match Cell.read c.state with
  | Finished outcome -> unwrap outcome
  | Pending _ ->
      let owner = call () in
      if Ir_task_pool.inside () then begin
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
  on_fill t (fun outcome -> submit c (fun () -> f (ctx.local ()) (unwrap outcome)));
  c

(* A cell filled as the task that f returns for t's value is. *)
let chain (ctx:context) t f =
  let c = cell () and step = cell () in
  on_fill t (fun outcome ->
    submit step (fun () -> f (ctx.local ()) (unwrap outcome));
    on_fill step (function
      | Done v -> on_fill (task v) (fill c)
      | Failed _ as error -> fill c error));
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

let resolve name : (context -> value list -> value option) option =
  let ok = Option.some in
  let bad () = fail "%s: unexpected arguments" name in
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
          List.iter (fun t -> on_fill (task t) (fill any)) (list_of name ts);
          ok (get any)
      | _ -> None)
  | "IO.cancel" -> unit_after (function [t] -> Atomic.set (task t).canceled true | _ -> bad ())
  | "IO.checkCanceled" -> flag (fun _ ->
      match current_task () with Some c -> Atomic.get c.canceled | None -> false)
  | "IO.getTaskState" -> Some (fun _ -> function
      | [t] -> ok (of_int (task_state (task t))) | _ -> None)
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
  | _ -> None
let () = at_exit (fun () -> if Sys.getenv_opt "LEANOX_GC_TRACE" <> None then
  Printf.eprintf "collections: %d minor, %d full\n%!" (Atomic.get minors) (Atomic.get majors))
