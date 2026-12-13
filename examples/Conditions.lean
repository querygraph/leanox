/- Conditional execution and proof erasure. -/
namespace Conditions

def gated (x : Nat) :=
  if x < 10 ∧ x ≠ 5 then x * x
  else if x = 10 ∨ x = 12 then 4 else 0

def same (x y : Nat) := decide (x = y)
def lazyPower (n : Nat) := if 100 < n then n else 2 ^ n
def lazyBool (b : Bool) (n : Nat) := b || decide (2 ^ n = 2)
def choose (b : Bool) (x y : List Nat) := if b then x else y
def pick (x : Nat) := if h : x = 1 then (fun (_ : x = 1) => x) h else 8
def inRange (lo hi x : Nat) := decide (lo ≤ x ∧ x < hi)

theorem hit : gated 3 = 9 := rfl
theorem miss : gated 5 = 0 := rfl
theorem gate : 4 < 7 ∧ 2 ≠ 0 := by decide
theorem yes : pick 1 = 1 := by decide
theorem no : pick 4 = 8 := rfl

end Conditions
