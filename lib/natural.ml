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

(* Nat.extendedGcd (Lean 4.37 lean_nat_extended_gcd): the gcd g and s, t
   with g = a*s + b*t. Lean asks GMP's mpz_gcdext unless an input is zero,
   the inputs are equal, or both are below 2^16, where it runs the
   Euclidean recurrence of its own definition. GMP's coefficients are the
   unique ones with |s| < b/(2g) and |t| < a/(2g), except that s = 1 when
   b = 2g; so any Bezout pair, normalized, gives them. *)
let extended_gcd a b =
  let small x = Z.leq x (Z.of_int 0xffff) in
  if Z.sign a = 0 || Z.sign b = 0 || Z.equal a b || (small a && small b) then
    let rec go r s t r' s' t' =
      if Z.sign r = 0 then r',s',t' else
      let q = Z.div r' r in
      go (Z.rem r' r) (Z.sub s' (Z.mul q s)) (Z.sub t' (Z.mul q t)) r s t in
    go a Z.one Z.zero b Z.zero Z.one
  else
    let g,s,_ = Z.gcdext a b in
    let n = Z.div b g in
    let s =
      if Z.equal n Z.one then Z.zero
      else if Z.equal n (Z.of_int 2) then Z.one
      else
        let s = Z.erem s n in
        if Z.gt (Z.mul s (Z.of_int 2)) n then Z.sub s n else s in
    g,s,Z.div (Z.sub g (Z.mul s a)) b
