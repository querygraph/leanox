namespace Leanox

/-- Composing a translation with itself doubles its displacement. -/
theorem square_translation (f : Nat → Nat) (k : Nat) (h : ∀ x, f x = x + k)
    (n x : Nat) :
    Nat.rec (motive := fun _ => Nat → Nat) f (fun _ ih a => ih (ih a)) n x =
      x + k * 2 ^ n := by
  induction n generalizing x with
  | zero =>
    rw [Nat.pow_zero, Nat.mul_one]
    exact h x
  | succ n ih =>
    let g := Nat.rec (motive := fun _ => Nat → Nat) f (fun _ ih a => ih (ih a)) n
    change g (g x) = _
    have hg : ∀ y, g y = y + k * 2 ^ n := ih
    rw [hg, hg, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two, Nat.add_assoc]

end Leanox
