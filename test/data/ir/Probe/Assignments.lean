module

public import Lean.MetavarContext

open Lean

-- MVarId hashes the wrapped name as a structure. Fill enough buckets
-- that using the name hash in just one of the three paths is visible.
private def checkKeys (n : Nat) : StateM MetavarContext Bool := do
  let key (i : Nat) : MVarId := ⟨.num `probe i⟩
  for i in [:96] do
    let id := key i
    let value := mkNatLit (n + i)
    match i % 3 with
    | 0 => id.assign value
    | 1 => modifyMCtx fun ctx => assignExp ctx id value
    | _ => modifyMCtx fun ctx => { ctx with eAssignment := ctx.eAssignment.insert id value }
  let ctx ← getMCtx
  for i in [:96] do
    let id := key i
    unless ← id.isAssigned do return false
    let expected := some (mkNatLit (n + i))
    unless ctx.getExprAssignmentExp id == expected && ctx.eAssignment.find? id == expected do
      return false
  return !(← (key 96).isAssigned)

public def assignmentKeys (n : Nat) : String := toString ((checkKeys n).run' {})
