open Generic

let () =
  let big = Z.shift_left Z.one 100 in
  let left = Fork (Leaf Z.zero, Leaf big) and right = Leaf Z.one in
  assert (lean_combine left right = Fork (left, right));
  let flags = Fork (Leaf true, Leaf false) in
  let marked = lean_annotate flags big in
  assert (marked = {lean_value=flags; lean_tag=big});
  assert (lean_swap marked = {lean_value=big; lean_tag=flags});
  let inner = Items_cons (Item_atom big, Items_empty) in
  let outer = Items_cons (Item_group inner, inner) in
  assert (lean_wrap outer = Item_group outer);
  match lean_combine (Fork (right, Leaf Z.minus_one)) left with
  | exception Invalid_argument _ -> ()
  | _ -> failwith "negative Nat in a tree"

(* Abstract payloads can be OCaml values with no concrete Lean codec.
   Check identity under duplication and independence between callers. *)
let () =
  assert ((lean_absent () : int option) = None);
  assert ((lean_absent () : string option) = None);
  assert (lean_foldPair ( ^ ) "a" "b" "c" = "abc");
  let digits = Option.get (lean_compose String.length string_of_int) in
  let results = Leanox_core.Parallel.init ~jobs:8 ~grain:1 256 (fun n ->
    let sum x y = lean_foldPair ( + ) 0 x y in
    let add = Option.get (lean_compose (sum n) String.length) in
    assert (add "abc" = n + 3);
    let cell = ref n in
    let f,other = lean_exchange cell (fun x -> x + n) in
    assert (other == cell && f 1 = n + 1);
    let marked = lean_mark true other in
    assert (marked.lean_tag && marked.lean_value == cell);
    match lean_duplicate (Leaf cell) with
    | Fork (Leaf a, Leaf b) -> incr a; assert (a == cell && a == b); !b
    | _ -> failwith "bad tree duplication") in
  Iarray.iteri (fun i n -> assert (n = i + 1)) results;
  Gc.full_major ();
  assert (digits 42 = 2 && digits 100 = 3)
