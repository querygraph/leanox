mutual
  inductive Root where
    | root (child : Layer 0)
  inductive Layer : Nat → Type where
    | endHere : Layer 0
    | next (tree : Root) : Layer 0
end

def keepTree (r : Root) := r
theorem keepTree_eq (r : Root) : keepTree r = r := by rfl
