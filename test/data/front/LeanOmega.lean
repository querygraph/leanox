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

def offsetWords (i : Nat) : Nat × Nat := (i / 2^64, i % 2^64)

-- Each half of a 128-bit offset fits in a 64-bit word. The proof
-- uses the same large numeral in the divisor and both bounds.
theorem splitOffset (i : Nat) (h : i < 2^128) :
    (offsetWords i).1 < 2^64 ∧ (offsetWords i).2 < 2^64 := by
  unfold offsetWords
  omega

#print axioms chunkBounds
#print axioms splitOffset
