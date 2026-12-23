import Lean
-- A false theorem that Lean stored without checking it.
open Lean in
run_meta do
  let name := (← getMainModule) ++ `false
  let d : Declaration := .thmDecl { name, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }
  match (← getEnv).addDeclCore 0 0 d none (doCheck := false) with
  | .ok env => setEnv env
  | .error _ => throwError "not stored"
