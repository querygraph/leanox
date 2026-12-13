-- Both kernels check the generated proofs for all inputs, including
-- arbitrary depths and two independent element universes.
namespace BooleanEquality

inductive Tree (α : Type u) (β : Type v) where
  | empty
  | key (a : α)
  | value (b : β)
  | node (x y : Tree α β)
deriving BEq, ReflBEq, LawfulBEq

theorem reflexive {α : Type u} {β : Type v} [BEq α] [BEq β]
    [ReflBEq α] [ReflBEq β] (x : Tree α β) : (x == x) = true :=
  beq_self_eq_true x

theorem sound {α : Type u} {β : Type v} [BEq α] [BEq β]
    [LawfulBEq α] [LawfulBEq β] (x y : Tree α β) (h : (x == y) = true) : x = y :=
  LawfulBEq.eq_of_beq h

theorem correct {α : Type u} {β : Type v} [BEq α] [BEq β]
    [LawfulBEq α] [LawfulBEq β] (x y : Tree α β) : (x == y) = true ↔ x = y := by
  constructor
  · intro h
    exact sound x y h
  · intro h
    rw [h]
    exact beq_self_eq_true y

structure Record (P : Prop) where
  label : Nat
  ready : Bool
  verified : P
  payload : Option Nat
deriving BEq, ReflBEq, LawfulBEq

theorem equalRecords {P : Prop} (x y : Record P) (h : (x == y) = true) : x = y :=
  LawfulBEq.eq_of_beq h

inductive Word where
  | read | write | close | flush | openFile
deriving BEq, ReflBEq, LawfulBEq

theorem equalWords (x y : Word) (h : (x == y) = true) : x = y :=
  LawfulBEq.eq_of_beq h

end BooleanEquality
