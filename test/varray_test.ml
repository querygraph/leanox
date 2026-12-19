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
  check_prefix (fun a -> assert (to_array (set a 1 7) = [|0;7|]));
  check_prefix (fun a -> assert (to_array (swap a 1 0) = [|1;0|]))

(* Read older versions built from a mixture of assignments and swaps,
   across the point where an update starts a new buffer. Keep every
   earlier version. *)
let () =
  let versions = Array.make 17 (empty (), [||]) in
  versions.(0) <- of_array [|0;1;2|], [|0;1;2|];
  for n = 1 to 16 do
    let prev, model = versions.(n-1) in
    let i = n mod 3 in
    versions.(n) <-
      if n mod 4 = 0 then set prev 1 n, [|model.(0);n;model.(2)|]
      else swap prev 0 i, Array.init 3 (fun j ->
        model.(if j = 0 then i else if j = i then 0 else j))
  done;
  let check (v, model) = assert (to_array v = model) in
  Array.iter check versions;
  for i = 16 downto 0 do check versions.(i) done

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
   copies of older versions made across domains. *)
let () =
  let whole = frozen 32 Fun.id in
  let prefix = pop whole in
  let left = set prefix 0 100 in
  let right = swap left 0 1 in
  let check i =
    for n = 0 to 999 do
      let a = if (i+n) mod 2 = 0 then left else right in
      assert (get a 0 = (if a == left then 100 else 1));
      let b = push prefix i in
      assert (get b 31 = i);
      assert (get whole 31 = 31);
      assert (get prefix 0 = 0)
    done in
  ignore (Leanox_core.Parallel.init ~jobs:8 ~grain:1 8 check)

(* Lock-free reads of the owning version race the in-place updates and
   copies that other domains make: each domain also updates versions it
   then discards. Every read of every version must see that version's
   elements. *)
let () =
  let n = 16 and depth = 48 in
  let versions = Array.make (depth + 1) (of_array (Array.init n Fun.id)) in
  let model = Array.make (depth + 1) (Array.init n Fun.id) in
  for k = 1 to depth do
    let i = (7 * k) mod n and v = 1000 * k in
    versions.(k) <- (if k mod 5 = 0 then swap versions.(k-1) i ((i+3) mod n) else set versions.(k-1) i v);
    model.(k) <- Array.copy model.(k-1);
    if k mod 5 = 0 then begin
      let j = (i+3) mod n in
      let x = model.(k).(i) in model.(k).(i) <- model.(k).(j); model.(k).(j) <- x
    end else model.(k).(i) <- v
  done;
  ignore (Leanox_core.Parallel.init ~jobs:8 ~grain:1 8 (fun d ->
    let seed = ref (d + 1) in
    for _ = 1 to 100_000 do
      seed := (!seed * 1103515245 + 12345) land 0x3fffffff;
      let k = !seed mod (depth + 1) in
      if !seed land 1 = 0 then ignore (set versions.(k) ((!seed lsr 2) mod n) (-1));
      for i = 0 to n - 1 do assert (get versions.(k) i = model.(k).(i)) done
    done))
