namespace Leanox

/-- The shortcut applies only to the standard Nat ordering. -/
theorem compare_nat (x y : Nat) :
    compare x y = (if x < y then Ordering.lt else if x = y then .eq else .gt) := rfl

theorem ordering_then (x y : Ordering) :
    x.then y = (match x with | .eq => y | _ => x) := by
  cases x <;> rfl

theorem conditional {α : Sort u} (p : Prop) [d : Decidable p] (x y : α) :
    (if p then x else y) = cond (decide p) x y := by
  cases d <;> rfl

end Leanox
