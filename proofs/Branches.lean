namespace Branches

theorem twice (p : Prop) (h : p) : p ∧ p := by
  constructor <;> assumption

theorem twiceNested (p : Prop) (h : p) : (p ∧ p) ∧ (p ∧ p) := by
  apply And.intro <;> constructor <;> exact h

theorem bothSides (p : Prop) (h : p) : p ∧ p := by
  refine And.intro ?_ ?_ <;> assumption

theorem collapse (p : Prop) (h : p ∨ p) : p := by
  cases h <;> assumption

theorem named (p : Prop) (h : p ∨ p) : p := by
  cases h <;> (rename_i hp; exact hp)

theorem nested (a b : Bool) : (a && b) = (b && a) := by
  cases a <;> cases b <;> rfl

theorem splitIf (a b : Nat) : (if a ≤ b then a else a) = a := by
  split <;> rfl

theorem either (a b : Nat) : a = a := by
  by_cases h : a ≤ b <;> rfl

theorem byBullet (a : Bool) : (a && true) = a := by
  cases a
  · rfl
  · rfl

theorem impossible (p : Prop) (h : False) : p := by
  cases h

def copy : Nat → Nat
  | 0 => 0
  | n+1 => Nat.succ (copy n)

theorem copy_eq (n : Nat) : copy n = n := by
  induction n <;> simp [copy, *]

theorem bothGoals (p : Prop) (hp : p) : p ∧ p := by
  constructor
  all_goals exact hp

theorem useHyp (p : Nat → Prop) (x : Nat) (h : p (1 + x)) : p (x + 1) := by
  simpa only [Nat.add_comm 1] using h

theorem reverseHyp (p : Nat → Prop) (x : Nat) (h : p (x + 1)) : p (1 + x) := by
  simpa only [Nat.add_comm 1] using h

theorem context (p : Nat → Prop) (x y : Nat) (e : x = y) (h : p (1 + x)) : p (y + 1) := by
  simp_all only [Nat.add_comm 1]

universe u

theorem swapEq {α : Type u} {x y : α} : x = y ↔ y = x :=
  Iff.intro Eq.symm Eq.symm

theorem forward {x y : Nat} (h : x = y) : y = x := swapEq.1 h
theorem backward {x y : Nat} (h : y = x) : x = y := swapEq.2 h

end Branches
