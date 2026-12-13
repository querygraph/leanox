/- The compiled fold starts with the zero case and visits indices
   0, ..., n-1 in order. The loop invariant relates any remaining
   number of steps to the value of the specification at its index. -/

noncomputable def specification.{u} (A : Type u) (base : A) (step : Nat → A → A)
    (n : Nat) : A :=
  @Nat.rec.{u+1} (fun _ => A) base step n

def advance.{u} (A : Type u) (step : Nat → A → A) : Nat → Nat → A → A
  | 0, _, acc => acc
  | left + 1, i, acc => advance A step left (Nat.succ i) (step i acc)

theorem shiftIndex (i k : Nat) : Nat.succ i + k = i + Nat.succ k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    change Nat.succ (Nat.succ i + n) = Nat.succ (i + Nat.succ n); rw [ih]

theorem foldInvariant.{u} (A : Type u) (base : A) (step : Nat → A → A) (count : Nat) :
    ∀ i : Nat, advance A step count i (specification A base step i) =
      specification A base step (i + count) := by
  induction count with
  | zero => intro i; rfl
  | succ k ih =>
    intro i
    rw [← shiftIndex i k]
    exact ih (Nat.succ i)

theorem zeroPlusIndex (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change Nat.succ (0 + k) = Nat.succ k; rw [ih]

theorem compiledFoldCorrect.{u} (A : Type u) (base : A) (step : Nat → A → A) (n : Nat) :
    advance A step n 0 base = specification A base step n := by
  change advance A step n 0 (specification A base step 0) = specification A base step n;
  rw [foldInvariant A base step n 0, zeroPlusIndex n]
