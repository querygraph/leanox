/- Constructor discrimination and field recovery. Each proof uses only
   eliminators and equality transport in the axiom-free environment. -/
namespace ConstructorProofs

inductive Color where
  | red
  | green
  | blue

theorem colorIndex : Color.ctorIdx Color.blue = 2 := rfl

theorem separate (h : Color.red = Color.green) : False := by
  injection h

inductive Packet (α : Type u) where
  | empty
  | data (tag : Nat) (payload : α) (valid : tag = tag)

theorem payload {α : Type u} (x y : α) (i j : Nat)
    (h : Packet.data i x rfl = Packet.data j y rfl) : x = y := by
  injection h with _ e

theorem sumTags {α : Type u} (x y : α) (i j : Nat)
    (h : Packet.data i x rfl = Packet.data j y rfl) : i + i = j + j := by
  injection h with e
  rw [e]

theorem disjoint (x : Nat) (h : Packet.data 1 x rfl = Packet.empty) : False := by
  contradiction

inductive Chain : Nat → Type where
  | empty : Chain 0
  | link (n : Nat) (tail : Chain n) : Chain (Nat.succ n)

theorem tail (n : Nat) (x y : Chain n)
    (h : Chain.link n x = Chain.link n y) : x = y := by
  injection h with _ e

theorem uncons (x y : Nat) (xs ys : List Nat)
    (h : Option.some (x :: xs) = Option.some (y :: ys)) : xs = ys := by
  injection h with e
  injection e with _ t

theorem successor (a b : Nat) (h : Nat.succ a = Nat.succ b) : a = b := by
  injection h

end ConstructorProofs
