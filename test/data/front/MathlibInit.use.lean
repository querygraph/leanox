import Mathlib.Init

set_option linter.tacticAnalysis.regressions.linarithToGrind true
lemma map_id_on {α : Type*} (xs : List α) : xs.map id = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]

#print axioms map_id_on
