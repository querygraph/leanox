(* Lean measures a numeral in whole 64-bit limbs, including one limb
   for zero. Only kernel reductions observe LEAN_NAT_MAX_SIZE. The
   runtime and generated programs use Natural directly. *)
let limit =
  match Option.bind (Sys.getenv_opt "LEAN_NAT_MAX_SIZE") int_of_string_opt with
  | Some n when n >= 0 -> n
  | _ -> 128 * 1024 * 1024

let bytes n =
  if Natural.immediate n then 8 else 8 * ((Z.numbits n + 63) / 64)

let refuse reason =
  failwith ("the kernel refused " ^ reason ^
            "; increase the LEAN_NAT_MAX_SIZE environment variable to allow it")

let check size =
  if size > limit then refuse "a `Nat` numeral because its size exceeds the maximum"

let checked n = check (bytes n); n

(* Under the default setting Natural's own allocation budget is
   tighter. Choose the operations once, outside either evaluator. *)
let tighter = limit < (Natural.max_bits + 63) / 64 * 8
let literal =
  if tighter then fun n -> Natural.bounded (checked n) else Natural.bounded
let succ =
  if tighter then fun n -> checked (Natural.succ n) else Natural.succ
let result f =
  if tighter then fun a b -> checked (f a b) else f
let add = result Natural.add
let sub = result Natural.sub
let mul = result Natural.mul

(* Power and left shift check a size estimate before allocating.
   Divide the limit instead of multiplying by a large exponent. *)
let count op n =
  if Z.numbits n > 32 then
    failwith ("the kernel refused to evaluate `" ^ op ^
              "` because its second argument does not fit in a 32-bit unsigned integer");
  Z.to_int n

let power x y =
  let k = count "Nat.pow" y in
  if k <> 0 && Z.gt x Z.one && bytes x > limit / k then
    refuse "to evaluate `Nat.pow` because the result would exceed the maximum numeral size";
  Natural.power x y

let shift_left x y =
  if Z.sign x <> 0 then
    check (bytes x + count "Nat.shiftLeft" y / 8 + 1);
  Natural.shift_left x y
