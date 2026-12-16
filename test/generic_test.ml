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
