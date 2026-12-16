def withProof {p : Prop} (_ : p) (x : Nat) := x
theorem withProof_eq {p : Prop} (h : p) (x : Nat) : withProof h x = x := by rfl
