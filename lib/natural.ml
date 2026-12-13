(* Shared by the checker and generated programs. The size bound is a
   Leanox resource limit. Exhaustion gives no verdict about an equation. *)
let max_bits = 8_000_000

(* Zarith represents small integers as immediates. A tag test on this
   hot path avoids crossing into C. No representation cast is needed. *)
let immediate (n:Z.t) = Obj.is_int (Obj.repr n)

let bounded n =
  if not (immediate n) && Z.numbits n > max_bits then
    failwith "natural number exceeds numeral budget";
  n

let succ x = bounded (Z.succ x)
let add x y = bounded (Z.add x y)
let sub x y = Z.max Z.zero (Z.sub x y)
let mul x y =
  if immediate x && immediate y then Z.mul x y
  else begin
    if Z.numbits x + Z.numbits y > max_bits + 1 then
      failwith "multiplication exceeds numeral budget";
    bounded (Z.mul x y)
  end
let div x y = if Z.equal y Z.zero then Z.zero else Z.div x y
let rem x y = if Z.equal y Z.zero then x else Z.rem x y
let power x y =
  if Z.numbits y > 32 then failwith "power exceeds numeral budget";
  if Z.equal y Z.zero then Z.one
  else if Z.leq x Z.one then x
  else if Z.gt y (Z.of_int (max_bits / Z.numbits x)) then
    failwith "power exceeds numeral budget"
  else Z.pow x (Z.to_int y)

let beq = Z.equal
let ble = Z.leq
let gcd = Z.gcd
let land_nat = Z.logand
let lor_nat = Z.logor
let xor_nat = Z.logxor
let shift_left x y =
  if Z.equal x Z.zero then Z.zero
  else if Z.gt y (Z.of_int (max_bits - Z.numbits x)) then
    failwith "shift exceeds numeral budget"
  else Z.shift_left x (Z.to_int y)
let shift_right x y =
  if Z.geq y (Z.of_int (Z.numbits x)) then Z.zero
  else Z.shift_right x (Z.to_int y)
