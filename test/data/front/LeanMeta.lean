import Lean.Meta

open Lean Meta

-- Rewrite only the outer variable in fun x y => x, under both binders.
def incrementOuter : MetaM Expr := do
  let nat := mkConst ``Nat
  let bind (n : Name) (e : Expr) := mkLambda n .default nat e
  let term := bind `x (bind `y (mkBVar 1))
  let body := SubExpr.Pos.ofArray #[1, 1]
  viewSubexpr (fun vars e => do
    unless vars.size == 2 && e == vars[0]! do throwError "wrong binder") body term
  let result ← replaceSubexpr (fun e => pure (mkApp (mkConst ``Nat.succ) e)) body term
  check result
  return result

#eval show MetaM String from do return toString (← ppExpr (← incrementOuter))
