(* Lean measures a numeral in whole 64-bit limbs, including one limb
   for zero. Only kernel reductions observe LEAN_NAT_MAX_SIZE. The
   runtime and generated programs use Natural, whose budget is tighter. *)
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

(* A small numeral takes one limb. Only a limit below that refuses it. *)
let checked n =
  if limit < 8 || not (Natural.immediate n) then check (bytes n); n

let literal = checked
let succ n = checked (Z.succ n)
let add a b = checked (Z.add a b)
let sub a b = checked (Natural.sub a b)
let mul a b = checked (Z.mul a b)

(* Power and left shift check a size estimate before allocating.
   Divide the limit instead of multiplying by a large exponent. *)
let count op n =
  if Z.numbits n > 32 then
    failwith ("the kernel refused to evaluate `" ^ op ^
              "` because its second argument does not fit in a 32-bit unsigned integer");
  Z.to_int n

let power x y =
  let k = count "Nat.pow" y in
  if k = 0 then Z.one
  else if Z.leq x Z.one then x
  else if bytes x > limit / k then
    refuse "to evaluate `Nat.pow` because the result would exceed the maximum numeral size"
  else Z.pow x k

let shift_left x y =
  if Z.sign x = 0 then x else begin
    let n = count "Nat.shiftLeft" y in
    check (bytes x + n / 8 + 1);
    Z.shift_left x n
  end
