namespace Leanox

/-- Exhaustive enumeration can inspect each supplied decision bit. -/
theorem finite_decision {n : Nat} (P : Fin n → Prop) [DecidablePred P] :
    decide (∀ i, P i) = (List.finRange n).all (fun i => decide (P i)) := by
  apply Bool.eq_iff_iff.mpr
  simp [List.all_eq_true]

theorem finite_equality {n : Nat} (x y : Fin n) :
    decide (x = y) = Nat.beq x.val y.val := rfl

theorem indexed_default {α : Type u} (xs : List α) (x d : α) (tail : List α) :
    (xs ++ x :: tail).getD xs.length d = x := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact ih

theorem empty_domain : (∀ i : Fin 0, i = i) := by decide

theorem last_counterexample :
    ¬ (∀ i : Fin 9, i = (if i.val = 8 then (0 : Fin 9) else i)) := by decide

theorem nested_domain :
    (∀ i : Fin 5, ∀ j : Fin 7, (i.val + j.val : Nat) = i.val + j.val) := by decide

private def wrappedEq (i : Fin 2) : Decidable (i = i) := inferInstance

theorem wrapped_decision :
    @decide _ (@Nat.decidableForallFin 2 (fun i => i = i) wrappedEq) = true := by decide

end Leanox
