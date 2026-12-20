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

type ownership = Owned | Observed | Released | Watched
type promise = { result : cell; ownership : ownership Atomic.t }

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
let try_fill c outcome = Cell.try_fill c.state outcome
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

module Dropped = Ir_dropped.Make (struct
  type t = promise
  type nonrec cell = cell
  let cell p = p.result
  let pending = pending
  let on_fill c k = on_fill c (fun _ -> k ())
  let dropped c = fill c (Done unit)
end)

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
          let beats = !(Ir_heartbeat.here ()) in
          let restore_profile = Ir_profile.suspend () in
          let restore_frames = Ir_prof.suspend () in
          Dropped.begin_wait ();
          on_fill c (fun _ ->
            Ir_task_pool.resume worker (fun () ->
              Domain.DLS.set current task;
              set_kernel_ticks used;
              Ir_heartbeat.here () := beats;
              restore_profile ();
              restore_frames ();
              Effect.Deep.continue k ());
            Dropped.end_wait ()))
      | _ -> None }

(* Run body as the job that fills c. Every priority shares the pool, so a
   dedicated task that blocks in the system holds one worker. *)
let submit c body =
  let job () =
    Domain.DLS.set current (Some c);
    set_kernel_ticks 0;
    Ir_heartbeat.here () := 0;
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
  Ir_task_pool.start ~fiber ~on_idle:Dropped.check;
  Ir_task_pool.submit job

(* End the wait while the filler still counts as busy. Otherwise the
   collector sees an idle pool between a signal and the caller waking.
   A host failure can also end this wait, even if c never fills. *)
let block owner c =
  let counted = Atomic.make true in
  let finish () = if Atomic.exchange counted false then Dropped.end_wait () in
  Dropped.begin_wait ();
  on_fill c (fun _ -> finish (); Ir_task_call.wake owner);
  Dropped.check ();
  try Ir_prof.blocked (fun () -> Ir_task_call.wait owner (fun () -> pending c))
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

(* Drop detection matters only once the result task has escaped and
   no native operation owns the promise. Either event can come first.
   The domain observing the second event registers exactly once. *)
let make_promise state = {result=cell (); ownership=Atomic.make state}
let owned_promise () = make_promise Owned
let promise () = make_promise Released

let rec transition p event =
  let state = Atomic.get p.ownership in
  let next = match state,event with
    | Owned,`Observe -> Observed
    | Owned,`Release -> Released
    | Released,`Observe | Observed,`Release -> Watched
    | _ -> state in
  if state <> next then
    if not (Atomic.compare_and_set p.ownership state next) then transition p event
    else if next = Watched && pending p.result then begin
      Dropped.watch p;
      (* On cancellation a waiter may already be asleep. *)
      if event = `Release then Dropped.check ()
    end

let release p = transition p `Release
let result_task p = transition p `Observe; p.result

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
      | [p] -> ok (of_foreign (Task (result_task (the_promise p)))) | _ -> None)
  | "_private.Init.System.Promise.0.IO.Option.getOrBlock!" -> Some (fun _ -> function
      | [o] ->
          (match to_option o with
           | Some v -> ok v
           | None ->
               prerr_endline "PANIC: Promise dropped without being resolved";
               ok (get (cell ())))
      | _ -> None)
  | _ -> None
