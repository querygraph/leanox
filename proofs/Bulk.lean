/- A closed argument is opaque to de Bruijn substitution. A natural
   number identifies such a term. Arguments are in innermost-first
   order, the reverse of the application spine. -/
namespace Bulk

inductive Slot where
  | bound (i : Nat)
  | closed (id : Nat)

inductive Tree where
  | leaf (x : Slot)
  | app (f x : Tree)
  | lam (body : Tree)

def applySlot (f : Nat → Slot) : Slot → Slot
  | .bound i => f i
  | .closed x => Slot.closed x

def shift : Slot → Slot
  | .bound i => Slot.bound (Nat.succ i)
  | .closed x => Slot.closed x

def under (f : Nat → Slot) : Nat → Slot
  | 0 => Slot.bound 0
  | i + 1 => shift (f i)

def walk : Tree → (Nat → Slot) → Tree
  | .leaf x, f => Tree.leaf (applySlot f x)
  | .app a b, f => Tree.app (walk a f) (walk b f)
  | .lam b, f => Tree.lam (walk b (under f))

theorem shiftApply (g : Nat → Slot) (x : Slot) :
    applySlot (under g) (shift x) = shift (applySlot g x) := by
  cases x with
  | bound i => rfl
  | closed a => rfl

theorem underCompose (f g h : Nat → Slot) (ok : ∀ i : Nat, applySlot g (f i) = h i)
    (i : Nat) : applySlot (under g) (under f i) = under h i := by
  cases i with
  | zero => rfl
  | succ j =>
    change applySlot (under g) (shift (f j)) = shift (h j)
    rw [shiftApply, ok j]

theorem compose (t : Tree) : ∀ f g h : Nat → Slot,
    (∀ i : Nat, applySlot g (f i) = h i) → walk (walk t f) g = walk t h := by
  induction t with
  | leaf x =>
    intro f g h ok
    cases x with
    | closed a => rfl
    | bound i =>
      change Tree.leaf (applySlot g (f i)) = Tree.leaf (h i)
      rw [ok i]
  | app a b ia ib =>
    intro f g h ok
    change Tree.app (walk (walk a f) g) (walk (walk b f) g) = Tree.app (walk a h) (walk b h)
    rw [ia f g h ok, ib f g h ok]
  | lam b ih =>
    intro f g h ok
    change Tree.lam (walk (walk b (under f)) (under g)) = Tree.lam (walk b (under h))
    rw [ih (under f) (under g) (under h) (underCompose f g h ok)]

theorem underId (f : Nat → Slot) (ok : ∀ i : Nat, f i = Slot.bound i)
    (i : Nat) : under f i = Slot.bound i := by
  cases i with
  | zero => rfl
  | succ j =>
    change shift (f j) = shift (Slot.bound j)
    rw [ok j]

theorem identity (t : Tree) : ∀ f : Nat → Slot,
    (∀ i : Nat, f i = Slot.bound i) → walk t f = t := by
  induction t with
  | leaf x =>
    intro f ok
    cases x with
    | closed a => rfl
    | bound i =>
      change Tree.leaf (f i) = Tree.leaf (Slot.bound i)
      rw [ok i]
  | app a b ia ib =>
    intro f ok
    change Tree.app (walk a f) (walk b f) = Tree.app a b
    rw [ia f ok, ib f ok]
  | lam b ih =>
    intro f ok
    change Tree.lam (walk b (under f)) = Tree.lam b
    rw [ih (under f) (underId f ok)]

def lookup : List Nat → Nat → Slot
  | [], i => Slot.bound i
  | x :: _, 0 => Slot.closed x
  | _ :: xs, i + 1 => lookup xs i

def sequential : List Nat → Tree → Tree
  | [], t => t
  | x :: xs, t => sequential xs (walk t (lookup [x]))

theorem next (x : Nat) (xs : List Nat) (i : Nat) :
    applySlot (lookup xs) (lookup [x] i) = lookup (x :: xs) i := by
  cases i with
  | zero => rfl
  | succ j => rfl

theorem bulk_correct (xs : List Nat) : ∀ t : Tree, sequential xs t = walk t (lookup xs) := by
  induction xs with
  | nil =>
    intro t
    exact Eq.symm (identity t (lookup []) (fun _ => rfl))
  | cons x rest ih =>
    intro t
    exact Eq.trans (ih (walk t (lookup [x])))
      (compose t (lookup [x]) (lookup rest) (lookup (x :: rest)) (next x rest))

end Bulk
