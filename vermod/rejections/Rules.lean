def first (x y : Nat) := x
theorem bound (x y : Nat) : Nat.le (first x y) x := Nat.le_refl x
theorem partialBound (x : Nat) : Nat.le (first x x) x := Nat.le_refl x
theorem swappedBound (x y : Nat) : Nat.le (first y x) y := Nat.le_refl y
theorem assumedBound (x y : Nat) (h : Nat.le (first x y) y) : Nat.le (first x y) y := h
def choosesFirst (x y : Nat) : Prop := first x y = x
theorem viaPredicate (x y : Nat) : choosesFirst x y := by rfl
theorem unrelated (x : Nat) : x = x := by rfl
theorem proofOnly (x y : Nat) : x = x := Eq.refl (first x y)
axiom assumptionOnly : first 0 0 = 1
theorem intermediate : first 0 0 = 1 := assumptionOnly
theorem untrusted : first 0 0 = 1 := intermediate
