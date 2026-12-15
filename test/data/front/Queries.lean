import Lean.Meta.Check
import Lean.Elab.Command

open Lean Meta

def duplicate {α : Type} (x : α) := (x, x)

run_meta do
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let e := mkApp2 (mkConst ``duplicate) (mkConst ``Nat) n
    checkWithKernel e
    let env ← getEnv
    let lctx ← getLCtx
    let .ok ty := Kernel.check env lctx e | throwError "check failed"
    let .ok v := Kernel.whnf env lctx e | throwError "whnf failed"
    let .ok true := Kernel.isDefEq env lctx e v | throwError "conversion failed"
    logInfo m!"{v} : {ty}"
    let .ok bytes := Kernel.whnf env lctx (mkProj ``String 0 (mkStrLit "ab"))
      | throwError "string projection failed"
    logInfo m!"{bytes}"

#eval duplicate 7
