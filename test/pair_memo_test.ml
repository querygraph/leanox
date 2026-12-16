open Leanox_core

(* Many distinct pairs share the same low bits through every resize.
   Negative scratch ids, positive input ids and zero results are valid. *)
let () =
  let cache = Pair_memo.create () in
  let key i = #(i lsl 12, (i mod 3) lsl 12) in
  for i = -256 to 256 do
    assert (not (Pair_memo.mem cache (key i)));
    Pair_memo.add cache (key i) i
  done;
  for i = -256 to 256 do
    let #(x,y) = key i in
    assert (not (Pair_memo.mem cache #(x,y+4096)));
    match Pair_memo.find cache #(x,y) with
    | This result -> assert (result = i)
    | Null -> assert false
  done
