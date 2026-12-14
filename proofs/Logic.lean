/- Proof-building operations used in scheduling and validation. -/
namespace Logic

theorem pair (p q : Prop) (h : p ∧ q) : q ∧ p := by
  constructor
  · exact h.right
  · exact h.left

theorem feed (p q r : Prop) (f : p → q → r) (hp : p) (hq : q) : r := by
  apply f
  · assumption
  · assumption

theorem combine (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  refine And.intro ?_ ?_
  · exact hp
  · exact hq

theorem either (p q : Prop) (h : p ∨ q) : q ∨ p := by
  cases h with
  | inl hp =>
    right
    exact hp
  | inr hq =>
    left
    exact hq

theorem witness (x : Nat) : ∃ y : Nat, y = x ∧ y ≤ x := by
  refine ⟨x, ?_, ?_⟩
  · rfl
  · apply Nat.le_refl

theorem unique (x y : Nat) (h : x = y) :
    ∃ z : Nat, x = z ∧ ∀ w : Nat, w = y → w = z := by
  refine ⟨y, h, ?_⟩
  intro w hw
  assumption

theorem noConflict (p : Prop) (h : p ∧ ¬p) : False := by
  have hp := h.left
  exact h.right hp

theorem iffPair (p q : Prop) : p ∧ q ↔ q ∧ p := by
  constructor
  · intro h
    exact pair _ _ h
  · intro h
    exact pair _ _ h

theorem impossible (p : Prop) (h : False) : p := by
  exfalso
  assumption

theorem nonzero (n : Nat) : 0 < Nat.succ n := by
  exact Nat.succ_pos _

def select {α : Type} (p : Prop) [Decidable p] (a b : α) : α :=
  if p then a else b

theorem selectSame {α : Type} (p : Prop) [Decidable p] (a : α) :
    select p a a = a := by
  unfold select
  split
  · rfl
  · rfl

theorem chosen (x y : Nat) : select (x ≤ y) x y ≤ x := by
  unfold select
  by_cases h : x ≤ y
  · rw [ite_eq_left h]
    exact Nat.le_refl _
  · rw [ite_eq_right h]
    exact Nat.le_of_not_le h

theorem ifWitness (p : Prop) [Decidable p] : (if p then p else ¬p) := by
  split
  · rename_i hp
    exact hp
  · assumption

theorem dependentIf (x : Nat) :
    (if h : x = 1 then (fun (_ : x = 1) => x) h else x) = x := by
  split
  · rfl
  · rfl

theorem decisionSides (p : Prop) [d : Decidable p] : ¬ p ∨ p := by
  cases d with
  | isTrue h => exact Or.inr h
  | isFalse h => exact Or.inl h

theorem decisionImplicit (p : Prop) [d : Decidable p] : ¬ p ∨ p := by
  cases d with
  | isFalse => apply Or.inl; assumption
  | isTrue => apply Or.inr; assumption

theorem decisionGuard (p : Prop) [d : Decidable p] :
    (if p then true else false) = decide p := by
  cases d <;> rfl

theorem swapPair {p q : Prop} : p ∧ q ↔ q ∧ p := iffPair p q

theorem reversedPair (p q : Prop) (h : q ∧ p) : p ∧ q := by
  apply swapPair.mpr
  exact h

end Logic

namespace Decisions

private def bit (P : Nat → Prop) [DecidablePred P] (x : Nat) : Bool := decide (P x)

theorem applyBit (P : Nat → Prop) [d : DecidablePred P] (x : Nat) :
    bit P x = @decide (P x) (d x) := rfl

theorem rel (P : Nat → Nat → Prop) [d : DecidableRel P] (x y : Nat) :
    decide (P x y) = @decide (P x y) (d x y) := rfl

end Decisions
