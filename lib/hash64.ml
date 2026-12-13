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
