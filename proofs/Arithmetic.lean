/- Equations for the pinned definitions used by literal reduction.
   Open arguments force the ordinary recursive definitions to participate.
   These statements do not assume any behavior of Zarith. -/

noncomputable def addByRecursion (x y : Nat) : Nat :=
  @Nat.rec.{1} (fun _ => Nat) x (fun _ r => Nat.succ r) y

theorem addByRecursionCorrect (x y : Nat) : Nat.add x y = addByRecursion x y := by
  induction y with
  | zero => rfl
  | succ n ih =>
    change Nat.succ (Nat.add x n) = Nat.succ (addByRecursion x n); rw [ih]

theorem zeroTimes (n : Nat) : Nat.mul 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Nat.add (Nat.mul 0 n) 0 = 0; rw [ih]

theorem timesZero (n : Nat) : Nat.mul n 0 = 0 := rfl

theorem powerZero (x : Nat) : Nat.pow x 0 = 1 := rfl

theorem powerOneBase (n : Nat) : Nat.pow 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Nat.mul (Nat.pow 1 n) 1 = 1; rw [ih]

theorem powerZeroBase (n : Nat) : Nat.pow 0 (Nat.succ n) = 0 := by
  change Nat.mul (Nat.pow 0 n) 0 = 0; exact timesZero (Nat.pow 0 n)
