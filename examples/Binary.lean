def sharedDivisor (a b : Nat) := Nat.gcd a b
theorem divisorExample : sharedDivisor 504 156 = 12 := by rfl
