(* Lean represents signed and unsigned words by the same bit pattern.
   The low bits of a native Int64 result give wrapping arithmetic at
   every width. Only operations that observe the sign need to extend it. *)
open Ir_value

type sign = Signed | Unsigned

let family = function
  | "UInt8" -> Some (8,Unsigned) | "Int8" -> Some (8,Signed)
  | "UInt16" -> Some (16,Unsigned) | "Int16" -> Some (16,Signed)
  | "UInt32" -> Some (32,Unsigned) | "Int32" -> Some (32,Signed)
  | "UInt64" | "USize" -> Some (64,Unsigned)
  | "Int64" | "ISize" -> Some (64,Signed)
  | _ -> None

let target op =
  if String.starts_with ~prefix:"to" op then
    family (String.sub op 2 (String.length op - 2))
  else None

let to_single f = Int32.float_of_bits (Int32.bits_of_float f)

(* Zarith rounds directly to double. Going through a rounded double
   on the way to single can lose which side of a midpoint the integer
   was on. Keep the 24 significant bits, a guard bit and a sticky bit. *)
let float_of_z ~single n =
  if not single then Z.to_float n else
  let bits = Z.numbits n in
  if bits <= 53 then to_single (Z.to_float n) else
  let m = Z.abs n and shift = bits - 25 in
  let top = Z.to_int (Z.shift_right m shift) in
  let sticky = if Z.equal (Z.extract m 0 shift) Z.zero then 0 else 1 in
  let f = Float.ldexp (float_of_int (2 * top + sticky)) (shift - 1) in
  to_single (if Z.sign n < 0 then -.f else f)

(* Truncation followed by saturation, including infinities. *)
let from_float (bits,sign) =
  let limit = Z.shift_left Z.one (if sign = Signed then bits - 1 else bits) in
  let low = if sign = Signed then Z.neg limit else Z.zero in
  let high = Z.pred limit in
  let lower = Z.to_float low and upper = Z.to_float high in
  fun f ->
    let n = if Float.is_nan f then Z.zero else if f <= lower then low
      else if f >= upper then high else Z.of_float f in
    of_z (Z.extract n 0 bits)

let mask bits = Int64.shift_right_logical Int64.minus_one (64 - bits)
let narrow bits =
  let m = mask bits in
  fun n -> of_uint64 (Int64.logand n m)

let extend sign bits =
  let shift = 64 - bits in
  match sign with
  | Unsigned -> Fun.id
  | Signed -> fun n -> Int64.shift_right (Int64.shift_left n shift) shift

(* Lean's signed division truncates toward zero. Divide by zero returns
   zero and the original dividend as the remainder. Avoid a hardware
   overflow on the minimum signed value divided by minus one. *)
let quotient sign a b =
  if b = 0L then 0L else match sign with
  | Unsigned -> Int64.unsigned_div a b
  | Signed -> if b = -1L then Int64.neg a else Int64.div a b

let remainder sign a b =
  if b = 0L then a else match sign with
  | Unsigned -> Int64.unsigned_rem a b
  | Signed -> if b = -1L then 0L else Int64.rem a b

(* Resolve once per declaration. The shift count is reduced modulo
   the width even for negative signed counts. All widths are powers of two. *)
let resolve (bits,sign) op : (value list -> value option) option =
  let word = narrow bits and number = extend sign bits in
  let magnitude a = match sign with
    | Unsigned -> to_z a
    | Signed -> Z.of_int64 (number (to_uint64 a)) in
  let cmp = match sign with Signed -> Int64.compare | Unsigned -> Int64.unsigned_compare in
  let shift n = Int64.to_int n land (bits - 1) in
  let[@inline] unary f = Some (function [a] -> Some (f a) | _ -> None) in
  let[@inline] binary f = Some (function
    | [a;b] -> Some (f (to_uint64 a) (to_uint64 b))
    | _ -> None) in
  let[@inline] arithmetic f = binary (fun a b -> word (f a b)) in
  let[@inline] compare f = binary (fun a b -> of_bool (f (cmp (number a) (number b)))) in
  match op with
  | "add" -> arithmetic Int64.add
  | "sub" -> arithmetic Int64.sub
  | "mul" -> arithmetic Int64.mul
  | "div" -> arithmetic (fun a b -> quotient sign (number a) (number b))
  | "mod" -> arithmetic (fun a b -> remainder sign (number a) (number b))
  | "abs" -> unary (fun a -> word (Int64.abs (number (to_uint64 a))))
  | "land" -> arithmetic Int64.logand
  | "lor" -> arithmetic Int64.logor
  | "xor" -> arithmetic Int64.logxor
  | "shiftLeft" -> arithmetic (fun a n -> Int64.shift_left a (shift n))
  | "shiftRight" ->
      let right = match sign with
        | Signed -> Int64.shift_right | Unsigned -> Int64.shift_right_logical in
      arithmetic (fun a n -> right (number a) (shift n))
  | "complement" -> unary (fun a -> word (Int64.lognot (to_uint64 a)))
  | "neg" -> unary (fun a -> word (Int64.neg (to_uint64 a)))
  | "decEq" -> binary (fun a b -> of_bool (Int64.equal a b))
  | "decLt" -> compare (fun c -> c < 0)
  | "decLe" -> compare (fun c -> c <= 0)
  | "repr" -> unary (fun a -> of_string (Z.to_string (magnitude a)))
  | "ofNat" | "ofNatLT" | "ofNat32" | "ofInt" ->
      unary (fun a -> of_z (Z.extract (to_z a) 0 bits))
  | "toNat" | "toBitVec" | "ofBitVec" -> unary Fun.id
  | "toInt" -> unary (fun a -> of_z (magnitude a))
  | "log2" -> unary (fun a -> of_int (max 0 (Z.numbits (to_z a) - 1)))
  | "toFloat" | "toFloat32" ->
      let single = op = "toFloat32" in
      unary (fun a -> of_float (float_of_z ~single (magnitude a)))
  | _ ->
      (* Unsigned targets take the bit pattern. Signed targets take
         the source value, sign-extended if necessary. *)
      (match target op with
       | Some (n,s) ->
           let convert = narrow n in
           let read = if s = Signed then number else Fun.id in
           unary (fun a -> convert (read (to_uint64 a)))
       | None -> None)
