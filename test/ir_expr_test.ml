open Leanox

(* Give every node the same cached hash. The left branch of each
   application is shared with the right, even across many levels. *)
let node tag fields = Ir_value.with_scalars tag fields (Bytes.make 8 '\000')
let var i = node Ir_expr.bvar [|Ir_value.of_int i|]
let app f x = node Ir_expr.app [|f;x|]

let rec tree n t = if n = 0 then t else tree (n-1) (app t t)

let () =
  let program = Ir_eval.link ~jobs:1 [] in
  let ctx = Ir_eval.context (Ir_eval.machine ~fuel:100 program) in
  let equal = Ir_expr.equal ctx ~binders:true in
  let a = tree 32 (var 0) and b = tree 32 (var 0) in
  assert (equal a b);
  assert (not (equal (app (var 0) a) (app (var 1) b)));
  assert (not (equal a (var 0)));
  assert (Ir_expr.less ctx ~use_hash:true (var 0) (var 1));
  let rec spine n f = if n = 0 then f else spine (n-1) (app f (var 0)) in
  assert (equal (spine 50000 a) (spine 50000 b))
