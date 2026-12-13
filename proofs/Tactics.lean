/- Structural induction over unary and list data. The matcher binds
   induction hypotheses, and rw transports through equality elimination. -/
def repeatNat : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.succ (repeatNat n)

theorem repeatId (n : Nat) : repeatNat n = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change Nat.succ (repeatNat k) = Nat.succ k; rw [ih]

def firstOrZero (xs : List Nat) :=
  match xs with
  | x :: _ => x
  | [] => 0

def listCopy : List Nat → List Nat
  | [] => []
  | x :: xs => x :: listCopy xs

theorem copyId (xs : List Nat) : listCopy xs = xs := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    change x :: listCopy tail = x :: tail; rw [ih]

theorem firstCopy (xs : List Nat) : firstOrZero (listCopy xs) = firstOrZero xs := by
  cases xs with
  | nil => rfl
  | cons x tail => rfl
