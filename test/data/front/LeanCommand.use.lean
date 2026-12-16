import Lean.Elab.Command

open Lean Elab Command

namespace Demo

run_cmd do
  let saved ← getLevelNames
  withScope (fun s => { s with levelNames := `u :: saved }) do
    unless (← getLevelNames) == `u :: saved do throwError "missing local universe"
  unless (← getLevelNames) == saved do throwError "universe escaped scope"
  let name := mkIdent `generated
  elabCommand (← `(def $name : Nat := 6 * 7))
  liftTermElabM do
    let ty ← Meta.inferType (mkConst `Demo.generated)
    unless ← Meta.isDefEq ty (mkConst ``Nat) do throwError "expected Nat"

end Demo

example : Demo.generated = 42 := rfl
#eval Demo.generated
