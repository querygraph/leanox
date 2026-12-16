import LeanTactics

open Work

example : cost [5, 8] = 13 := by decide

example (xs ys : List Nat) : (totals (xs ++ ys)).units = cost xs + cost ys := by
  rw [merge]

example (xs ys : List Nat) (h : cost xs ≤ 5 ∧ cost ys ≤ 8) : cost (xs ++ ys) ≤ 13 :=
  cost_bounded xs ys 5 8 h

#eval checkBranches
#check Totals.ext
#print axioms cost_append
#print axioms cost_bounded
#print axioms merge
#print axioms overhead
