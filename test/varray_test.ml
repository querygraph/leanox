(* Shortening a persistent array must preserve the whole source, even
   when the first access to its backing store uses the shorter view. *)
open Leanox.Varray

let check_prefix use =
  let full = frozen 4 Fun.id in
  let part = pop (pop full) in
  use part;
  assert (get full 3 = 3);
  assert (to_array full = [|0;1;2;3|]);
  assert (to_array part = [|0;1|])

let () =
  check_prefix (fun a -> assert (to_array a = [|0;1|]));
  check_prefix (fun a -> assert (to_array (push a 5) = [|0;1;5|]));
  check_prefix (fun a -> assert (to_array (set a 1 7) = [|0;7|]))

(* A failed read cannot strand the family lock. *)
let () =
  let failed = ref false in
  let a = frozen 3 (fun i ->
    if i = 1 && not !failed then (failed := true; raise Exit);
    i) in
  (match to_array a with exception Exit -> () | _ -> assert false);
  assert (to_array a = [|0;1;2|])

(* Competing first updates must materialize one complete buffer. *)
let () =
  let reads = Atomic.make 0 in
  let whole = frozen 128 (fun i -> Atomic.incr reads; i) in
  let short = pop whole in
  ignore (Leanox_core.Parallel.init ~jobs:8 ~grain:1 8 (fun i ->
    let changed = push short i in
    assert (get changed 127 = i);
    assert (to_array whole = Array.init 128 Fun.id)));
  assert (Atomic.get reads = 128)

(* Simultaneous readers exercise both immutable prefixes and the
   reversals of a difference path shared across domains. *)
let () =
  let whole = frozen 32 Fun.id in
  let prefix = pop whole in
  let left = set prefix 0 100 in
  let right = set left 0 200 in
  let check i =
    for n = 0 to 999 do
      let a = if (i+n) mod 2 = 0 then left else right in
      assert (get a 0 = (if a == left then 100 else 200));
      let b = push prefix i in
      assert (get b 31 = i);
      assert (get whole 31 = 31);
      assert (get prefix 0 = 0)
    done in
  ignore (Leanox_core.Parallel.init ~jobs:8 ~grain:1 8 check)
