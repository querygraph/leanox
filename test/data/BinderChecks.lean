module
prelude
public import Init.Data.Nat.Lemmas
public import Init.PropLemmas

public section

def bump (n : Nat) := 1 + n

@[simp] theorem slide (n : Nat) : bump n = n + 1 := Nat.add_comm 1 n

theorem nested (f : Nat → Nat → Nat) :
    (fun (x : Nat) (y : Nat) => f (bump x) (bump y)) = (fun (x : Nat) (y : Nat) => f (x + 1) (y + 1)) := by
  simp only [slide]

theorem allBumps (P : Nat → Prop) (h : ∀ n : Nat, P (bump n)) :
    ∀ n : Nat, P (n + 1) := by
  simp only [slide] at h
  exact h

theorem someBump (P : Nat → Prop) :
    (∃ n : Nat, P (bump n)) ↔ (∃ n : Nat, P (n + 1)) := by
  simp

theorem viaPartial (n : Nat) : (0 = n) ↔ (n = 0) := by
  simp only [eq_comm (a := (0 : Nat))]

theorem viaOffset (n x : Nat) : x ^ (n + 1) = x ^ n * x := by
  simp only [Nat.pow_succ]

theorem numerals (P : Prop) : (1 < 0 ∨ P) ↔ P := by
  simp

instance : HAppend Nat Bool Nat where
  hAppend n b := if b then n else 0

theorem differentTypes (n : Nat) : n ++ true = n := by
  rfl

theorem leftEmpty {α : Type} (xs : List α) : [] ++ xs = xs := by
  rfl

theorem rightEmpty {α : Type} (xs : List α) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x :: (xs ++ []) = x :: xs
    rw [ih]

theorem rwPartial (n : Nat) (P : Prop → Prop) (h : P (n = 0)) : P (0 = n) := by
  rw [eq_comm (a := (0 : Nat))]
  exact h
