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

namespace Varying
inductive Side where
  | left
  | right

def Payload : Side → Type
  | .left => Nat
  | .right => Bool

def read (x : Payload side) : Nat :=
  match side with
  | .left => Nat.succ x
  | .right => if Bool.not x then 4 else 2

def flip (x : Payload side) : Payload side :=
  match side with
  | .left => Nat.succ x
  | .right => Bool.not x

def indirect (x : Payload side) (f : Payload side → Nat) : Nat :=
  match side with
  | .left => f (Nat.add x 2)
  | .right => f (Bool.not x)

def nested (side : Side) (x : Payload side) : Nat :=
  1 + (match side with
  | .left => Nat.add x 3
  | .right => if Bool.not x then 2 else 1)

def hidden (side : Side) {x : Payload side} : Nat :=
  match (generalizing := true) side with
  | .left => Nat.succ x
  | .right => if Bool.not x then 7 else 6

theorem readNat (x : Nat) : read (side := .left) x = Nat.succ x := rfl
theorem readBool : read (side := .right) true = 2 := rfl
theorem flipNat (x : Nat) : flip (side := .left) x = Nat.succ x := rfl
theorem flipBool (b : Bool) : flip (side := .right) b = Bool.not b := rfl
theorem nestedRight : nested .right false = 3 := rfl
theorem hiddenRight : hidden .right (x := false) = 7 := rfl

theorem transport (x : Payload side) (P : Payload side → Prop) (h : P x) : P x :=
  match side with
  | .left => (h : (P : Nat → Prop) x)
  | .right => (h : (P : Bool → Prop) x)

theorem indirectNat (n : Nat) (f : Nat → Nat) :
    indirect (side := .left) n f = f (Nat.add n 2) := rfl
theorem indirectBool (b : Bool) (f : Bool → Nat) :
    indirect (side := .right) b f = f (Bool.not b) := rfl

def keep (side : Side) (x : Payload side) (f : Payload side → Nat) : Nat :=
  match (generalizing := false) side with
  | .left => f x
  | .right => Nat.succ (f x)

def asAction (x : Payload side) : Option Nat := do
  match (dependent := true) (generalizing := true) side with
  | .left => return Nat.succ x
  | .right => return if Bool.not x then 9 else 7

theorem noChange (n : Nat) (f : Nat → Nat) : keep .left n f = f n := rfl
theorem act : asAction (side := .right) true = some 7 := rfl

inductive Packet where
  | mk (s : Side) (payload : Payload s)

def unpack (p : Packet) : Nat :=
  match p with
  | .mk .left x => Nat.succ x
  | .mk .right x => if Bool.not x then 8 else 5

theorem leftPacket (n : Nat) : unpack (.mk .left n) = Nat.succ n := rfl
theorem rightPacket : unpack (.mk .right false) = 8 := rfl

end Varying
