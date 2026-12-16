import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Basic

lemma swapTail (a b c : ℤ) : a + b + c = a + c + b := by
  rw [Int.add_assoc, Int.add_comm b c, ← Int.add_assoc]

lemma reverseSum (a b : ℕ) : ((a + b : ℕ) : ℤ) = (b : ℤ) + (a : ℤ) := by
  rw [Nat.add_comm]
  rfl

#print axioms swapTail
#print axioms reverseSum
