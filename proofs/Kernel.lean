/- Executable model of Leanox's universe simplifier.
   This file is checked with Lean and its declarations replayed by Leanox. -/
namespace Leanox

inductive Level where
  | zero
  | param (i : Nat)
  | succ (u : Level)
  | max (u v : Level)
  | imax (u v : Level)
deriving DecidableEq

def Level.eval (ρ : Nat → Nat) : Level → Nat
  | .zero => 0
  | .param i => ρ i
  | .succ u => (u.eval ρ).succ
  | .max u v => Nat.max (u.eval ρ) (v.eval ρ)
  | .imax u v => if v.eval ρ = 0 then 0 else Nat.max (u.eval ρ) (v.eval ρ)

def Level.positive : Level → Bool
  | .succ _ => true
  | .max u v => u.positive || v.positive
  | .imax _ v => v.positive
  | _ => false

theorem positive_sound (ρ : Nat → Nat) (u : Level) (h : u.positive) :
    0 < u.eval ρ := by
  induction u with
  | zero | param => contradiction
  | succ => exact Nat.succ_pos _
  | max u v ihu ihv =>
    simp only [Level.positive, Bool.or_eq_true] at h
    cases h with
    | inl hu => exact Nat.lt_of_lt_of_le (ihu hu) (Nat.le_max_left _ _)
    | inr hv => exact Nat.lt_of_lt_of_le (ihv hv) (Nat.le_max_right _ _)
  | imax u v _ ihv =>
    have hv := ihv h
    rw [Level.eval, ite_eq_right (Nat.ne_of_gt hv)]
    exact Nat.lt_of_lt_of_le hv (Nat.le_max_right _ _)

def smartIMax (u v : Level) : Level :=
  if v = .zero ∨ u = .zero ∨ u = .succ .zero ∨ u = v then v
  else if v.positive then .max u v else .imax u v

theorem smartIMax_sound (ρ : Nat → Nat) (u v : Level) :
    (smartIMax u v).eval ρ = (Level.imax u v).eval ρ := by
  unfold smartIMax
  split
  · rename_i h
    rcases h with rfl | rfl | rfl | rfl
    · rfl
    · simp [Level.eval]
    · simp only [Level.eval]
      split
      · assumption
      · rename_i h
        exact (Nat.max_eq_right (Nat.one_le_iff_ne_zero.mpr h)).symm
    · simp [Level.eval]
  · split
    · rename_i h
      rw [Level.eval, Level.eval, ite_eq_right (Nat.ne_of_gt (positive_sound ρ v h))]
    · rfl

/- The offset comparison first exposes actual Nat addition. These
   implications establish the arithmetic invariant for a shared base.
   They do not model the kernel's unfolding or its step budget. -/
theorem offset_agree (x a b c : Nat) (h : a + b = c) : x + a + b = x + c := by
  rw [Nat.add_assoc, h]

theorem offset_cancel (x a b c : Nat) (h : x + a + b = x + c) : a + b = c := by
  exact Nat.add_left_cancel (Eq.trans (Eq.symm (Nat.add_assoc x a b)) h)

end Leanox
