import Lean.Elab.Tactic.Omega

-- Four elements per chunk. Division chooses the chunk containing i,
-- even when the last chunk is short.
theorem chunkBounds (n i : Nat) (hi : i < n) :
    4 * (i / 4) ≤ i ∧ i < 4 * (i / 4) + 4 ∧ i / 4 < (n + 3) / 4 := by
  omega

theorem twoChoices (x y : Int) (lo : 2 * x ≤ y) (hi : y < 2 * x + 2) :
    y = 2 * x ∨ y = 2 * x + 1 := by
  omega

theorem nextMultiple (x : Nat) (hx : x % 4 = 3) : (x + 1) % 4 = 0 := by
  omega

#print axioms chunkBounds
