import Lean.Elab.Command
open Lean

-- The compiler may copy the recursor's family names into a partial
-- definition. Lean's kernel ignores that metadata.
run_cmd Lean.Elab.Command.liftCoreM do
  let .recInfo rv ← getConstInfo ``Nat.rec | throwError "expected Nat.rec"
  addDecl <| .defnDecl {
    name := `partialWithFamilyNames
    levelParams := []
    type := mkConst ``Nat
    value := mkNatLit 7
    safety := .partial
    hints := .opaque
    all := rv.all
  }
