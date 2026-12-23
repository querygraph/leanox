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

def Level.base : Level → Level
  | .succ u => u.base
  | u => u

def Level.offset : Level → Nat
  | .succ u => u.offset + 1
  | _ => 0

theorem eval_base (ρ : Nat → Nat) (u : Level) :
    u.eval ρ = u.base.eval ρ + u.offset := by
  induction u with
  | succ u ih => exact congrArg Nat.succ ih
  | zero | param | max | imax => rfl

def Level.hasArm : Level → Level → Bool
  | .max x y, u => decide (x = u) || decide (y = u)
  | _, _ => false

theorem hasArm_le (ρ : Nat → Nat) (u v : Level) (h : v.hasArm u) :
    u.eval ρ ≤ v.eval ρ := by
  cases v with
  | max x y =>
    simp only [Level.hasArm, Bool.or_eq_true] at h
    cases h with
    | inl hx =>
      rw [← of_decide_eq_true hx]
      exact Nat.le_max_left _ _
    | inr hy =>
      rw [← of_decide_eq_true hy]
      exact Nat.le_max_right _ _
  | zero => contradiction
  | succ _ => contradiction
  | param _ => contradiction
  | imax _ _ => contradiction

/-- The simplifications of Lean's `mk_max`, in its order. -/
def smartMax (u v : Level) : Level :=
  if u = .zero ∨ u = v then v
  else if v = .zero then u
  else if v.hasArm u then v
  else if u.hasArm v then u
  else if u.base = v.base then (if v.offset < u.offset then u else v)
  else .max u v

theorem eval_right (ρ : Nat → Nat) (u v : Level) (h : u.eval ρ ≤ v.eval ρ) :
    v.eval ρ = (Level.max u v).eval ρ :=
  (Nat.max_eq_right h).symm

theorem eval_left (ρ : Nat → Nat) (u v : Level) (h : v.eval ρ ≤ u.eval ρ) :
    u.eval ρ = (Level.max u v).eval ρ :=
  (Nat.max_eq_left h).symm

theorem smartMax_sound (ρ : Nat → Nat) (u v : Level) :
    (smartMax u v).eval ρ = (Level.max u v).eval ρ := by
  unfold smartMax
  split
  · rename_i h
    cases h with
    | inl h =>
      apply eval_right
      rw [h]
      exact Nat.zero_le _
    | inr h =>
      apply eval_right
      rw [h]
      exact Nat.le_refl _
  · split
    · rename_i h
      apply eval_left
      rw [h]
      exact Nat.zero_le _
    · split
      · rename_i h
        exact eval_right ρ u v (hasArm_le ρ u v h)
      · split
        · rename_i h
          exact eval_left ρ u v (hasArm_le ρ v u h)
        · split
          · rename_i h
            split
            · rename_i lt
              apply eval_left
              rw [eval_base ρ u, eval_base ρ v, h]
              exact Nat.add_le_add_left (Nat.le_of_lt lt) _
            · rename_i ge
              apply eval_right
              rw [eval_base ρ u, eval_base ρ v, h]
              exact Nat.add_le_add_left (Nat.le_of_not_lt ge) _
          · rfl

def smartIMax (u v : Level) : Level :=
  if v = .zero ∨ u = .zero ∨ u = .succ .zero ∨ u = v then v
  else if v.positive then smartMax u v else .imax u v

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
      rw [smartMax_sound, Level.eval, Level.eval, ite_eq_right (Nat.ne_of_gt (positive_sound ρ v h))]
    · rfl

/- The offset comparison first exposes actual Nat addition. These
   implications establish the arithmetic invariant for a shared base.
   They do not model the kernel's unfolding or its step budget. -/
theorem offset_agree (x a b c : Nat) (h : a + b = c) : x + a + b = x + c := by
  rw [Nat.add_assoc, h]

theorem offset_cancel (x a b c : Nat) (h : x + a + b = x + c) : a + b = c := by
  exact Nat.add_left_cancel (Eq.trans (Eq.symm (Nat.add_assoc x a b)) h)

end Leanox
