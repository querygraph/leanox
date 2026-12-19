(* Runtime functions whose Lean signature has UInt64 or USize parameters
   or results, with those words unboxed. Compiled code calls them
   directly by the names in [names] (tools/ir_aot_values.ml), as it calls
   compiled functions with word signatures, so a hash or an expression's
   data word never becomes a number on the heap; Ir_primitive boxes
   around the same functions for the interpreter. *)
open Ir_value

let expr_data e : int64_u = unbox64 (Ir_expr_compare.data e)
let mk_app_data (f : int64_u) (a : int64_u) : int64_u =
  unbox64 (Ir_expr_compare.mk_app_data_word (box64 f) (box64 a))
(* ptrAddrUnsafe {α} (a : @& α) : USize, the type argument erased. *)
let ptr_addr (_ : value) v : int64_u = pointer_word v
let mix_hash (a : int64_u) (b : int64_u) : int64_u = unbox64 (Hash64.mix (box64 a) (box64 b))

(* Lean name, OCaml name in this module. *)
let names = [
  "Lean.Expr.data", "expr_data";
  "Lean.Expr.mkAppData", "mk_app_data";
  "mixHash", "mix_hash";
  "ptrAddrUnsafe", "ptr_addr";
]
