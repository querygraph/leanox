/- The native path parses and checks this file without a Lean installation. -/
def explicitId.{u} (α : Sort u) (a : α) : α := a

theorem keepLeft (P Q : Prop) : P → Q → P := by
  intro hp hq
  exact hp

theorem selfImplication : ∀ P : Prop, P → P := by
  intro P hp
  assumption

def square (n : Nat) := n * n

def sumSquares (x y : Nat) : Nat :=
  let a := square x; a + square y

theorem identityTest (n : Nat) : explicitId.{1} Nat n = n := by rfl

theorem triple : sumSquares 3 4 = 25 := rfl
