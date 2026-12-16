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

-- Step.rec and Batch.parts share a hash-trie bucket. Their order in
-- the private module tests how the kernel restores nested families.
mutual
  inductive Step where
    | one
    | parallel (batch : Batch)
  inductive Batch where
    | parts (steps : List Step)
end

end Count
