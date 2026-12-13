/- Constructor discrimination and field recovery. Each proof uses only
   eliminators and equality transport in the axiom-free environment. -/
namespace ConstructorProofs

-- A disabled index leaves the name free and discrimination still works.
set_option genCtorIdx false in
inductive Priority where
  | low
  | medium
  | high

def Priority.ctorIdx : Priority → Nat
  | .low => 2
  | .medium => 1
  | .high => 0

theorem customIndex : Priority.ctorIdx .low = 2 := rfl

theorem separatePriorities (h : Priority.low = Priority.high) : False := by
  injection h

-- The option was local to Priority.
inductive Color where
  | red
  | green
  | blue

theorem colorIndex : Color.ctorIdx Color.blue = 2 := rfl

theorem separate (h : Color.red = Color.green) : False := by
  injection h

section
set_option genCtorIdx false

inductive Indexed (α : Type u) : Nat → Type u where
  | empty : Indexed α 0
  | item (x : α) : Indexed α 0

def Indexed.ctorIdx {α : Type u} {n : Nat} (x : Indexed α n) : Nat :=
  match x with
  | .empty => 1
  | .item _ => 0

theorem distinct {α : Type u} (x : α)
    (h : Indexed.item x = Indexed.empty) : False := by
  injection h

theorem impossible {α : Type u} (x : α)
    (e : Indexed.item x = Indexed.empty) : False := by
  contradiction
end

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
