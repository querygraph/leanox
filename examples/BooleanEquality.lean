namespace Compare

inductive Tree (α : Type) where
  | empty
  | leaf (a : α)
  | pair (l r : Tree α)
deriving BEq, ReflBEq, LawfulBEq

inductive Color where
  | red | green | blue | cyan | yellow | black | white | gray | purple | orange
deriving BEq, ReflBEq, LawfulBEq

def tree (a b : Nat) := Tree.pair (.leaf a) (.pair .empty (.leaf b))

def same (x y : Nat) := tree 1 x == tree 1 y

def color (x y : Color) := x == y

def compareWith {α : Type} [BEq α] (a b : α) :=
  Tree.pair (.leaf a) .empty == Tree.pair (.leaf b) .empty

abbrev byParity : BEq Nat where
  beq x y := x % 2 == y % 2

def parity (x y : Nat) := @compareWith Nat byParity x y

theorem different : same 4 5 = false := rfl
theorem custom : parity 4 6 = true := rfl
theorem tags : color .cyan .purple = false := rfl
theorem sameTag : color .purple .purple = true := rfl
end Compare
