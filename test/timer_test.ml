(* Detach a callback before a competing operation, then deliver it late.
   One timer per test makes a single outstanding alarm sufficient. *)
open Leanox

module Clock = struct
  type alarm = Z.t * int
  let time = ref Z.zero
  let now () = !time
  let deadline = fst
  let sequence = ref 0
  let queued = ref None
  let at time fire =
    assert (!queued = None);
    incr sequence;
    let key = time,!sequence in
    queued := Some (key,fun () -> fire key);
    key
  let disarm key = match !queued with
    | Some (k,_) when k = key -> queued := None
    | _ -> ()
  let current () = fst (Option.get !queued)
  let take () =
    let _,fire = Option.get !queued in
    queued := None;
    fire
end

module Timer = Ir_timer.Make (Clock)
open Timer

let pending (p : Ir_task.promise) = Ir_task.pending p.result

let () =
  let t = create (Z.of_int 60_000) false in
  let p = next t in
  let old = Clock.take () in
  reset t;
  let replacement = Clock.current () in
  old ();
  assert (Clock.current () = replacement && next t == p && pending p);
  let old = Clock.take () in
  cancel t;
  let fresh = next t in
  let replacement = Clock.current () in
  old ();
  assert (Clock.current () = replacement && fresh != p && pending fresh);
  Clock.take () ();
  assert (not (pending fresh) && next t == fresh);
  let t = create Z.zero true in
  let first = next t in
  assert (Clock.deadline (Clock.current ()) = Z.zero);
  Clock.take () ();
  assert (not (pending first) && !Clock.queued = None);
  (* Skip many unobserved periods and retain the one-millisecond phase. *)
  Clock.time := Z.of_int 10_500_000;
  let second = next t in
  assert (Clock.deadline (Clock.current ()) = Z.of_int 11_000_000);
  Clock.time := Clock.deadline (Clock.current ());
  Clock.take () ();
  let third = next t in
  assert (not (pending second) && pending third && next t == third);
  assert (Clock.deadline (Clock.current ()) = Z.of_int 12_000_000);
  let old = Clock.take () in
  stop t;
  old ();
  assert (!Clock.queued = None && pending third)
