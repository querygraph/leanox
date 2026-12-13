/- Model the publication of class instances for one class. The inputs
   are the registrations of already deduplicated modules in import order.
   The module workers may prepare their lists independently. -/
namespace Instances

structure Candidate where
  priority : Nat
  key : Nat

def insert (x : Candidate) : List Candidate → List Candidate
  | [] => [x]
  | y :: ys =>
    match Nat.ble y.priority x.priority with
    | Bool.true => x :: y :: ys
    | Bool.false => y :: insert x ys

def publish : List Candidate → List Candidate → List Candidate
  | [], state => state
  | x :: xs, state => publish xs (insert x state)

def combine : List Candidate → List Candidate → List Candidate
  | [], ys => ys
  | x :: xs, ys => x :: combine xs ys

theorem publishSplit (xs ys : List Candidate) :
    ∀ s : List Candidate, publish (combine xs ys) s = publish ys (publish xs s) := by
  induction xs with
  | nil => intro s; rfl
  | cons x tail ih =>
    intro s
    exact ih (insert x s)

theorem leSelf (n : Nat) : Nat.ble n n = Bool.true := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih

theorem newestFirst (p a b : Nat) (tail : List Candidate) :
    insert (Candidate.mk p a) (Candidate.mk p b :: tail) =
      Candidate.mk p a :: Candidate.mk p b :: tail := by
  change (match Nat.ble p p with
    | Bool.true => Candidate.mk p a :: Candidate.mk p b :: tail
    | Bool.false => Candidate.mk p b :: insert (Candidate.mk p a) tail) =
      Candidate.mk p a :: Candidate.mk p b :: tail
  rw [leSelf p]

inductive Ahead (x : Candidate) : List Candidate → Prop where
  | nil : Ahead x []
  | cons (y : Candidate) (ys : List Candidate)
      (higher : Nat.ble y.priority x.priority = Bool.false)
      (rest : Ahead x ys) : Ahead x (y :: ys)

theorem keepHigher (x y : Candidate) (tail : List Candidate)
    (higher : Nat.ble y.priority x.priority = Bool.false) :
    insert x (y :: tail) = y :: insert x tail := by
  change (match Nat.ble y.priority x.priority with
    | Bool.true => x :: y :: tail
    | Bool.false => y :: insert x tail) = y :: insert x tail
  rw [higher]

theorem keepPrefix (x : Candidate) (front tail : List Candidate) (h : Ahead x front) :
    insert x (combine front tail) = combine front (insert x tail) := by
  induction h with
  | nil => rfl
  | cons y ys higher rest ih =>
    change insert x (y :: combine ys tail) = y :: combine ys (insert x tail)
    rw [keepHigher x y (combine ys tail) higher, ih]

-- The executable test labels each declaration by its registration index.
def number : List Nat → Nat → List Candidate
  | [], _ => []
  | p :: ps, i => Candidate.mk p i :: number ps (Nat.succ i)

def preference (priorities : List Nat) : List Nat :=
  (publish (number priorities 0) []).map Candidate.key

-- Filtering an ordered list may only skip candidates known to fail.
def keepIf (x : Candidate) (xs : List Candidate) : Bool → List Candidate
  | true => x :: xs
  | false => xs

def select (keep : Candidate → Bool) : List Candidate → List Candidate
  | [] => []
  | x :: xs => keepIf x (select keep xs) (keep x)

def first (ok : Candidate → Bool) : List Candidate → Option Nat
  | [] => none
  | x :: xs => if ok x then some x.key else first ok xs

theorem keepStep (ok : Candidate → Bool) (x : Candidate) (xs : List Candidate)
    (b : Bool) : (b = false → ok x = false) →
    first ok (keepIf x xs b) = first ok (x :: xs) := by
  cases b with
  | true => intro skip; rfl
  | false =>
    intro skip
    have miss : ok x = false := skip rfl
    change first ok xs = (if ok x then some x.key else first ok xs)
    rw [miss]
    rfl

theorem firstSelected (keep ok : Candidate → Bool)
    (skip : ∀ x : Candidate, keep x = false → ok x = false)
    (xs : List Candidate) :
    first ok (select keep xs) = first ok xs := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    change first ok (keepIf x (select keep tail) (keep x)) = first ok (x :: tail)
    rw [keepStep ok x (select keep tail) (keep x) (skip x)]
    change (if ok x then some x.key else first ok (select keep tail)) =
      (if ok x then some x.key else first ok tail)
    rw [ih]

-- Each label encodes the registration index and a head classification.
-- 0 is generic, 1 matches the query and 2 is a different inductive.
def tagged : List (Nat × Nat) → Nat → List Candidate
  | [], _ => []
  | x :: xs, i =>
    Candidate.mk (2 * x.1 + (if Nat.beq x.2 0 then 0 else 1)) (3 * i + x.2) ::
      tagged xs (i + 1)

def dispatch (entries : List (Nat × Nat)) : List Nat :=
  (select (fun x => Nat.ble (x.key % 3) 1) (publish (tagged entries 0) [])).map Candidate.key

-- A candidate succeeds only if its remaining prerequisites succeed.
-- A failed block must leave the next block available for search.
def resume : Option Nat → Option Nat → Option Nat
  | none, next => next
  | some key, _ => some key

theorem resumeStep (b : Bool) (k : Nat) (t u : Option Nat) :
    (if b then some k else resume t u) = resume (if b then some k else t) u := by
  cases b with
  | true => rfl
  | false => rfl

theorem firstSplit (ok : Candidate → Bool) (xs ys : List Candidate) :
    first ok (combine xs ys) = resume (first ok xs) (first ok ys) := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    change (if ok x then some x.key else first ok (combine tail ys)) =
      resume (if ok x then some x.key else first ok tail) (first ok ys)
    rw [ih]
    exact resumeStep (ok x) x.key (first ok tail) (first ok ys)

theorem retry (ok : Candidate → Bool) (xs ys : List Candidate)
    (miss : first ok xs = none) :
    first ok (combine xs ys) = first ok ys := by
  rw [firstSplit ok xs ys, miss]
  rfl

-- Keys 1 and 2 represent outputs Nat and Bool. Their scores are
-- independently available, and zero reports exhausted search.
def choose (keys : List Nat) (number flag : Bool) : Nat :=
  match first (fun x => if Nat.beq x.key 1 then number else flag)
      (keys.map (fun k => Candidate.mk 1000 k)) with
  | none => 0
  | some k => k

end Instances
