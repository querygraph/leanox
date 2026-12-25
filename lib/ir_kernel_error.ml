(* Lean.Environment, Kernel.Exception. Keep the constructor indices
   and field order at the boundary with the Lean runtime. *)
open Ir_value

exception Rejected of value

let reject tag fields = raise (Rejected (obj tag fields))
let unknown_constant env name = reject 0 [|env;name|]
let already_declared env name = reject 1 [|env;name|]
let decl_type_mismatch env decl given = reject 2 [|env;decl;given|]
let decl_has_mvars env name e = reject 3 [|env;name;e|]
let decl_has_fvars env name e = reject 4 [|env;name;e|]
let fun_expected env lctx e = reject 5 [|env;lctx;e|]
let type_expected env lctx e = reject 6 [|env;lctx;e|]
let let_type_mismatch env lctx name ~given ~expected =
  reject 7 [|env;lctx;name;given;expected|]
let app_type_mismatch env lctx e ~fn ~arg = reject 9 [|env;lctx;e;fn;arg|]
let invalid_proj env lctx e = reject 10 [|env;lctx;e|]
let thm_type_is_not_prop env name ty = reject 11 [|env;name;ty|]
let other msg = obj 12 [|of_string msg|]
let fail msg = raise (Rejected (other msg))
let deterministic_timeout () = raise (Rejected (of_int 13))
let interrupted () = raise (Rejected (of_int 16))

let except f =
  (* Not under [Sys.with_async_exns], which the effects of a waiting task
     cannot cross: here a stack overflow ends the program. *)
  try obj 1 [|f ()|] with
  | Rejected e -> obj 0 [|e|]
  | Failure msg | Invalid_argument msg -> obj 0 [|other msg|]
  | Type_checker.Recursion_limit -> obj 0 [|of_int 15|]
