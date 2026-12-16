import Lean.Elab.Declaration

namespace Count

mutual
  inductive Tree where
    | leaf
    | node (children : Forest)
  inductive Forest where
    | empty
    | cons (first : Tree) (rest : Forest)
end

mutual
  def leaves : Tree → Nat
    | .leaf => 1
    | .node children => total children
  def total : Forest → Nat
    | .empty => 0
    | .cons first rest => leaves first + total rest
end

def pair (x y : Tree) : Tree := .node (.cons x (.cons y .empty))

theorem leaves_pair (x y : Tree) : leaves (pair x y) = leaves x + leaves y := by
  rfl

#reduce leaves (pair .leaf (pair .leaf .leaf))
#print axioms leaves_pair

end Count
