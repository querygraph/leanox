def twice (n : Nat) := n + n

theorem twice_eq (n : Nat) : twice n = 2 * n := by
  rw [Nat.two_mul]
  rfl

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

theorem factorial_five : factorial 5 = 120 := by rfl

theorem swapPair {α β : Type} (p : α × β) : p.swap.swap = p := by rfl
