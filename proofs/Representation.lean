-- Derived method equations for an indexed family and a proof field.
-- The index is implicit in the constructor, printed only when explicit,
-- and always hashed in its position before the two data fields.
namespace Checking
inductive Chain (α : Type u) : Nat → Type u where
  | nil : Chain α 0
  | cons {n : Nat} (x : α) (xs : Chain α n) : Chain α (n + 1)
deriving Hashable, Repr

theorem hash_nil {α : Type u} [Hashable α] :
    hash (Chain.nil : Chain α 0) = UInt64.ofNat 0 := rfl

theorem hash_step {α : Type u} [Hashable α] {n : Nat} (x : α) (xs : Chain α n) :
    hash (Chain.cons x xs) = mixHash (mixHash (mixHash (UInt64.ofNat 1) (hash n)) (hash x)) (hash xs) := rfl

structure Box (α : Type u) where
  x : α
  proof : True
deriving Hashable, Repr

theorem hash_proof {α : Type u} [Hashable α] (x : α) (h : True) :
    hash (Box.mk x h) = mixHash (mixHash (UInt64.ofNat 0) (hash x)) (hash h) := rfl

def boxed (n : Nat) := reprStr (Box.mk n True.intro)
def chain (x y : Nat) := Chain.cons x (Chain.cons y (Chain.nil : Chain Nat 0))
def showChain (x y : Nat) := reprStr (chain x y)
def hashChain (x y : Nat) := (hash (chain x y)).toNat

theorem repr_nil {α : Type u} [Repr α] :
    repr (Chain.nil : Chain α 0) =
      Std.Format.group (Std.Format.nest (Int.ofNat 2) (Std.Format.text "Checking.Chain.nil")) := rfl

end Checking
