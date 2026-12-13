/- Capturing a step function and passing it explicitly give the same
   fold, for arbitrary element and accumulator types. -/
namespace LocalRec

def explicitFold.{u,v} {α : Type u} {β : Type v} (step : β → α → β) : List α → β → β
  | [], acc => acc
  | x :: xs, acc => explicitFold step xs (step acc x)

def fold.{u,v} {α : Type u} {β : Type v} (step : β → α → β)
    (seed : β) (xs : List α) : β :=
  go xs seed
where
  go : List α → β → β
    | [], acc => acc
    | x :: tail, acc => go tail (step acc x)

theorem lifted.{u,v} {α : Type u} {β : Type v} (step : β → α → β) (xs : List α) :
    ∀ seed : β, fold.go step xs seed = explicitFold step xs seed := by
  induction xs with
  | nil => intro seed; rfl
  | cons x tail ih => intro seed; exact ih (step seed x)

theorem foldCorrect.{u,v} {α : Type u} {β : Type v} (step : β → α → β)
    (seed : β) (xs : List α) : fold step seed xs = explicitFold step xs seed :=
  lifted step xs seed

def digits (base seed : Nat) (xs : List Nat) := fold (fun a x => a * base + x) seed xs

def localDigits (base seed : Nat) (xs : List Nat) : Nat :=
  let rec go : List Nat → Nat → Nat
    | [], acc => acc
    | x :: tail, acc => go tail (acc * base + x)
  go xs seed

theorem digitsCorrect (base : Nat) (xs : List Nat) :
    ∀ seed : Nat, localDigits base seed xs = digits base seed xs := by
  induction xs with
  | nil => intro seed; rfl
  | cons x tail ih => intro seed; exact ih (seed * base + x)

-- A loop with an invariant increment can compute the final accumulator
-- before entering the zero branch. The terminal function is arbitrary.
def repeatAdd (inc n seed : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k+1, acc => go k (inc + acc)
  go n seed

theorem zeroLeft (a : Nat) : 0 + a = a := by
  induction a with
  | zero => rfl
  | succ n ih => change Nat.succ (0 + n) = Nat.succ n; rw [ih]

theorem assoc (a b c : Nat) : (a + b) + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ n ih =>
    change Nat.succ ((a + b) + n) = Nat.succ (a + (b + n))
    rw [ih]

theorem repeatAddCorrect (inc n : Nat) :
    ∀ seed : Nat, repeatAdd inc n seed = inc * n + seed := by
  induction n with
  | zero => intro seed; exact Eq.symm (zeroLeft seed)
  | succ k ih =>
    intro seed
    change repeatAdd inc k (inc + seed) = (inc * k + inc) + seed
    rw [assoc]
    exact ih (inc + seed)

theorem finishCorrect.{u} {α : Type u} (finish : Nat → α) (inc n seed : Nat) :
    finish (repeatAdd inc n seed) = finish (inc * n + seed) :=
  congrArg finish (repeatAddCorrect inc n seed)

-- The backend also recognizes addition with the accumulator on the left.
def repeatRight (inc n seed : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k+1, acc => go k (acc + inc)
  go n seed

theorem succLeft (x y : Nat) : Nat.succ x + y = Nat.succ (x + y) := by
  induction y with
  | zero => rfl
  | succ k ih =>
    change Nat.succ (Nat.succ x + k) = Nat.succ (Nat.succ (x + k))
    rw [ih]

theorem swap (x y : Nat) : x + y = y + x := by
  induction y with
  | zero => exact Eq.symm (zeroLeft x)
  | succ n ih =>
    change Nat.succ (x + n) = Nat.succ n + x
    rw [ih, succLeft]

theorem repeatRightCorrect (inc n : Nat) :
    ∀ seed : Nat, repeatRight inc n seed = inc * n + seed := by
  induction n with
  | zero => intro seed; exact Eq.symm (zeroLeft seed)
  | succ k ih =>
    intro seed
    change repeatRight inc k (seed + inc) = (inc * k + inc) + seed
    rw [swap seed inc, assoc]
    exact ih (inc + seed)

end LocalRec
