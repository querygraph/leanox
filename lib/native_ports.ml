(* Lean functions ported by hand to OxCaml (GOAL.md, native ports).
   tools/ir_aot_values.ml compiles each listed function as a call to its
   port, with the machine and the function's own parameters. A checking
   build (LEANOX_AOT_NATIVE_CHECK=1) keeps the generated body as well,
   runs both on the same arguments and reports any difference in their
   results under the port's equality. A port has Lean's arity and
   receives and returns boxed values. *)
open Ir_value

let instantiate_beta_rev_range m e start stop args =
  Meta_infer_type.instantiate_beta_rev_range (Ir_eval.ctx m) e start stop args

(* Result equalities. *)
let expr_equal m a b = a == b || Ir_expr.equal (Ir_eval.ctx m) ~binders:true a b

(* Lean name, port, its result equality (OxCaml names in this module). *)
let names = [
  "Lean.Expr.instantiateBetaRevRange", "instantiate_beta_rev_range", "expr_equal";
]

let differences = Atomic.make 0 and checked = Atomic.make 0
(* A checking build's verdict on one call: the port's result is
   returned; a difference is reported on stderr with the call's name. *)
let check name same m (native : value) (generated : value) =
  let n = Atomic.fetch_and_add checked 1 + 1 in
  if n land (n - 1) = 0 && n >= 1024 then
    Printf.eprintf "native ports: %d calls checked, %d differences\n%!" n (Atomic.get differences);
  if not (same m native generated) then begin
    Atomic.incr differences;
    Printf.eprintf "native port %s differs from the generated code (%d)\n%!" name (Atomic.get differences)
  end;
  native
