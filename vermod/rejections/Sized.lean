inductive Sized (n : Nat) where
  | mk (value : Nat)
def keepSized (x : Sized 5) := x
theorem keepSized_eq (x : Sized 5) : keepSized x = x := by rfl
