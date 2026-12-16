set_option exponentiation.threshold 10000

def wrappedAdd (x y : Nat) := Nat.add x y

-- Unfolding wrappedAdd suffices, even when evaluating the power is forbidden.
theorem wrappedLeft : wrappedAdd (Nat.pow 2 8192) 1 = Nat.add (Nat.pow 2 8192) 1 := rfl
theorem wrappedRight : Nat.add (Nat.pow 2 8192) 1 = wrappedAdd (Nat.pow 2 8192) 1 := rfl

-- Here the two sides agree only after computing.
theorem requiresPower : Nat.pow 2 8192 = Nat.shiftLeft 1 8192 := rfl

def wrappedSucc (x : Nat) := Nat.succ x

theorem wrappedUnary : Nat.succ (Nat.pow 2 8192) = wrappedSucc (Nat.pow 2 8192) := rfl
