(* Control the gap between waking a caller and running it. An effect
   parks a test fiber until the test explicitly resumes it. *)
open Effect.Deep
[@@@alert "-unsafe_effects"]

module Cell = struct
  type t = {mutable ready : bool; mutable parked : (unit, unit) continuation option}
  type _ Effect.t += Sleep : t -> unit Effect.t
  let create () = {ready=false; parked=None}
  let await c = if not c.ready then Effect.perform (Sleep c)
  let runnable = Queue.create ()
  let wake c =
    assert (not c.ready);
    c.ready <- true;
    Option.iter (fun k -> Queue.push k runnable) c.parked
  let run f =
    try_with f () {
      effc = fun (type a) (e : a Effect.t) -> match e with
        | Sleep c -> Some (fun (k : (a, unit) continuation) -> c.parked <- Some k)
        | _ -> None }
  let resume () = continue (Queue.pop runnable) ()
  let count () = Queue.length runnable
end

module M = Leanox.Ir_monitor.Make (Cell)

let () =
  let m = M.create () and held = ref true and order = ref [] in
  let take () = not !held && (held := true; true) in
  let unlock () = M.release m (fun () -> held := false; Retry) in
  let start i = Cell.run (fun () -> M.acquire m take; order := i :: !order) in
  start 1; start 2; start 3;
  unlock ();
  assert (M.attempt m take);
  unlock ();
  assert (Cell.count () = 1);
  (* A fresh arrival wins the race. The selected waiter must queue
     again, and the next release must wake someone else. *)
  assert (M.attempt m take);
  Cell.resume ();
  assert (!order = [] && Cell.count () = 0);
  unlock (); Cell.resume ();
  assert (!order = [2]);
  unlock (); Cell.resume ();
  unlock (); Cell.resume ();
  assert (!order = [1;3;2] && Cell.count () = 0)

exception Stopped

let () =
  let m = M.create () and free = ref false and acquired = ref false in
  let start () = Cell.run (fun () ->
    M.acquire m (fun () -> !free);
    acquired := true) in
  start (); start ();
  M.release m (fun () -> free := true; Retry);
  (match discontinue (Queue.pop Cell.runnable) Stopped with
   | exception Stopped -> ()
   | () -> failwith "lost the host exception");
  assert (not !acquired && Cell.count () = 1);
  Cell.resume ();
  assert (!acquired)

let () =
  let cv = M.create () in
  let notify wake = M.release cv (fun () -> wake) in
  (* A notify during unlock comes before the caller has suspended. *)
  M.wait cv ~unlock:(fun () -> notify One);
  for _ = 1 to 4 do Cell.run (fun () -> M.wait cv ~unlock:ignore) done;
  notify Stay;
  assert (Cell.count () = 0);
  notify One; notify One;
  assert (Cell.count () = 2);
  notify All;
  assert (Cell.count () = 4);
  for _ = 1 to 4 do Cell.resume () done
