import Lean.Elab.Parallel
import Lean.Elab.Tactic.Induction
import Lean.Elab.Tactic.SimpArith
import Lean.Elab.Tactic.RCases
import Lean.Elab.Tactic.Ext
import Lean.Elab.Tactic.Calc
import Lean.Elab.Tactic.Decide
import Lean.Elab.Tactic.Simpa

namespace Work

def cost : List Nat → Nat
  | [] => 0
  | n :: ns => n + cost ns

theorem cost_append (xs ys : List Nat) : cost (xs ++ ys) = cost xs + cost ys := by
  induction xs with
  | nil => simp [cost]
  | cons n ns ih =>
    simpa only [List.cons_append, cost, ih] using (Nat.add_assoc n (cost ns) (cost ys)).symm

theorem cost_bounded (xs ys : List Nat) (a b : Nat) (h : cost xs ≤ a ∧ cost ys ≤ b) :
    cost (xs ++ ys) ≤ a + b := by
  rcases h with ⟨left, right⟩
  calc
    cost (xs ++ ys) = cost xs + cost ys := cost_append xs ys
    _ ≤ a + b := Nat.add_le_add left right

theorem overhead (xs : List Nat) (n : Nat) : cost (1 :: n :: xs) = n + cost xs + 1 := by
  simp +arith [cost]

@[ext] structure Totals where
  count : Nat
  units : Nat

def totals (xs : List Nat) : Totals := ⟨xs.length, cost xs⟩

theorem merge (xs ys : List Nat) :
    totals (xs ++ ys) = ⟨xs.length + ys.length, cost xs + cost ys⟩ := by
  ext
  · exact List.length_append
  · exact cost_append xs ys

-- Each task starts with the same open goal. The caller must receive
-- results in input order and retain its own unassigned metavariable.
open Lean Meta in
def checkBranches : MetaM Nat := do
  let hole ← mkFreshExprMVar (mkConst ``Nat)
  let fill (n : Nat) : MetaM Nat := do
    hole.mvarId!.assign (mkNatLit n)
    unless (← instantiateMVars hole) == mkNatLit n do throwError "lost assignment"
    return n
  let results ← MetaM.par' [fill 5, throwError "expected failure", fill 8]
  if ← hole.mvarId!.isAssigned then throwError "task assigned the caller's goal"
  match results with
  | [.ok 5, .error _, .ok 8] => return cost [5, 8]
  | _ => throwError "unexpected task results"

#eval checkBranches

end Work
