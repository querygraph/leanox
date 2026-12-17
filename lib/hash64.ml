(* slean-term/hash.rs, Lean runtime/hash.cpp. UInt64 arithmetic wraps. *)
let multiplier = 0xc6a4a7935bd1e995L
let times x = Int64.mul x multiplier
let scramble x = Int64.logxor x (Int64.shift_right_logical x 47)
let mix h k = times (Int64.logxor h (Int64.logxor (scramble (times k)) multiplier))

let string s =
  let n = String.length s in
  let h = ref (Int64.logxor 11L (times (Int64.of_int n))) in
  for i = 0 to n/8-1 do
    let k = times (scramble (times (String.get_int64_le s (i*8)))) in
    h := times (Int64.logxor !h k)
  done;
  for i = n land (-8) to n-1 do
    h := Int64.logxor !h (Int64.shift_left (Int64.of_int (String.get_uint8 s i)) (8*(i land 7)))
  done;
  if n land 7 <> 0 then h := times !h;
  scramble (times (scramble !h))

(* lean_uint32_mix_hash (Lean 4.37 lean.h): the block step of
   MurmurHash3_x86_32 with k ^= k >> 15 in place of the rotation. The
   operands are below 2^32; OCaml products wrap modulo 2^63, which keeps
   the low 32 bits exact. *)
let mix32 h k =
  let low x = x land 0xffffffff in
  let k = low (k * 0xcc9e2d51) in
  let k = low ((k lxor (k lsr 15)) * 0x1b873593) in
  let h = h lxor k in
  let h = low ((h lsl 13) lor (h lsr 19)) in
  low (h * 5 + 0xe6546b64)

(* lean_nat_hash (Lean 4.37 mpz.cpp hash_digits): a natural below 2^64
   is its own hash; a larger one mixes its 64-bit words, low first. *)
let nat_hash z =
  let word i = Z.to_int64 (Z.signed_extract z (64*i) 64) in
  let n = (Z.numbits z + 63) / 64 in
  let h = ref (word 0) in
  for i = 1 to n-1 do h := mix !h (word i) done;
  !h
