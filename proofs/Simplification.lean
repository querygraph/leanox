-- The proof of each use of simp is replayable without a tactic engine.
namespace Simplification

-- These are the two motives used by the simplifier. A changed hypothesis
-- supplies a proof of the new proposition. For a changed target, the
-- rest of the script supplies that proof and we recover the original.
theorem onHypothesis.{u} (α : Sort u) (P : α → Prop) (x y : α)
    (h : x = y) (p : P x) : P y :=
  @Eq.rec.{0,u} α x (fun z _ => P z) p y h

theorem onTarget.{u} (α : Sort u) (P : α → Prop) (x y : α)
    (h : x = y) (p : P y) : P x :=
  @Eq.rec.{0,u} α x (fun z _ => P z → P x) (fun q => q) y h p

def inc (n : Nat) := 1 + n

@[simp 1100] theorem inc_eq (n : Nat) : inc n = n + 1 := Nat.add_comm 1 n

@[simp] def plusTwo (n : Nat) := inc (inc n)

theorem expansion (n : Nat) : plusTwo n = n + 1 + 1 := by simp

theorem atHyp (n m : Nat) (h : inc n = m) : m = n + 1 := by
  simp at h
  exact Eq.symm h

theorem localRule (n m : Nat) (h : n = m) : inc n = m + 1 := by simp [h]

theorem reverseRule (n m : Nat) (h : n = m) : inc n = m + 1 := by simp [← h]

theorem fromContext (n m : Nat) (h : n = m) : inc n = m + 1 := by simp [*]

def read {α : Type u} {β : Type v} (f : α → Option β) (x : α) (d : β) := (f x).getD d

@[simp] theorem read_some {α : Type u} {β : Type v} {f : α → Option β}
    {x : α} {y : β} (d : β) (h : f x = some y) : read f x d = y := by
  unfold read
  rw [h]
  rfl

theorem total {α : Type u} {β : Type v} (g : α → β) (x : α) (d : β) :
    read (fun a => some (g a)) x d = g x := by simp

theorem commute (n m : Nat) : n + m = m + n := by simp only [Nat.add_comm]

theorem commuteRev (n m : Nat) : m + n = n + m := by simp only [Nat.add_comm]

theorem inc_one (x : Nat) (h : x = 1) : inc x = 2 := by
  rw [h]
  rfl

theorem conditional (x : Nat) (h : x = 1) : inc x = 2 := by
  simp only [inc_one, h]

theorem impossible (p : Prop) (h : true = false) : p := by
  simp at h

theorem continueAt (n m : Nat) (h : inc n = m) : n = n := by
  simp at h
  rfl

theorem guarded (n : Nat) (h : n = 0) : n + 0 = 0 := by
  rw [h]

theorem dischargeGuard (n : Nat) (h : n = 0) : n + 0 = 0 := by
  rw [guarded]
  exact h

theorem useFact (p : Nat → Prop) (hp : ∀ i : Nat, p i) (n : Nat) : p n := by
  simp only [hp]

theorem premise (P : Nat → Prop) (n : Nat) : P (inc n) → P (n + 1) := by simp [inc_eq]

-- A rewrite can mention a dictionary only on its right side.
universe u
class Action (α : Type u) where
  act : α → Nat

class Agrees {α : Type u} [Action α] (f : α → Nat) : Prop where
  agree (x : α) : f x = Action.act x

theorem actionRule {α : Type u} {a : Action α} {f : α → Nat} [h : @Agrees α a f] (x : α) :
    f x = @Action.act α a x := @Agrees.agree α a f h x

theorem useAgreement {α : Type u} [Action α] (f : α → Nat) [Agrees f] (x : α) :
    f x = Action.act x := by simp only [actionRule]

-- Here the carrier must be recovered from a matched operand.
theorem actionRuleSmall {α : Type} {a : Action α} {f : α → Nat} [h : @Agrees α a f] (x : α) :
    f x = @Action.act α a x := @Agrees.agree α a f h x

theorem useSmall {α : Type} [Action α] (f : α → Nat) [Agrees f] (x : α) :
    f x = Action.act x := by simp only [actionRuleSmall]

end Simplification
