(* A limit applies to the current task. Every checked signature and
   body consumes the same allowance, including across mutual blocks.
   An unchecked extension still builds inductives and quotients. *)
open Ir_value
module Error = Ir_kernel_error

type t =
  | Unchecked
  | Unlimited
  | Checked of { limit : int; cancelled : value option }

let checked limit token =
  if limit == unit && is_num token then Unlimited else
  let n = to_uint64 limit in
  let limit =
    if n = 0L || Int64.unsigned_compare n (Int64.of_int max_int) > 0
    then max_int else Int64.to_int n in
  (* Init.System.CancelToken sets its Boolean reference after resolving
     the promise. Structural errors precede the cancellation check. *)
  let cancelled =
    if is_num token then None else Some (field_of (field_of token 0) 1) in
  Checked {limit; cancelled}

let check_interrupt = function
  | Checked {cancelled=Some flag; _} when to_bool (ref_get flag) -> Error.interrupted ()
  | _ -> ()

(* The counter stops at the largest representable native count. *)
let add_ticks a b = a + min (max_int - a) b

(* Bill the larger of checker steps and fresh scratch terms. Scratch
   ids start at -1 and decrease on each allocation. The step limit
   acts during reduction and the allocation limit at checker exit.
   Lean's kernel can consume a different number of units. *)
let[@inline always] with_checker scope env d f =
  let past = Ir_task.kernel_ticks () in
  let fuel = match scope with
    | Checked {limit; _} when limit < max_int -> max 0 (limit - past)
    | _ -> max_int in
  let c = Type_checker.checker ~fuel env d in
  let finish () =
    let steps = if c.fuel < 0 then add_ticks fuel 1 else fuel - c.fuel in
    let used = max steps (-c.a.next) in
    Ir_task.set_kernel_ticks (add_ticks past used);
    if c.fuel < 0 || used > fuel then Error.deterministic_timeout () in
  match f c with
  | result -> finish (); result
  | exception e -> finish (); raise e
