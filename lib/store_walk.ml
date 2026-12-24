(* Follow references in a flat term DAG. The caller decides which
   subtrees still need visiting. The loader stamps a whole declaration,
   while the kernel only follows references into the current block. *)
module S = Store

let constants edition nodes ~enter ~add ~literal =
  let known s = add (literal s) in
  let rec visit t =
    if enter t then begin
      let p = S.width * t in
      let k = nodes.S.%(p) land 15 in
      if k = S.const then add nodes.S.%(p+1)
      else if k = S.app || k = S.lam || k = S.pi then (visit nodes.S.%(p+1); visit nodes.S.%(p+2))
      else if k = S.let_ then (visit nodes.S.%(p+1); visit nodes.S.%(p+2); visit nodes.S.%(p+3))
      else if k = S.proj then (add nodes.S.%(p+1); visit nodes.S.%(p+3))
      else List.iter known (S.literal_constants edition k)
    end in
  visit
