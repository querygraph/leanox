namespace OperatorLaws

theorem map_some (f : Nat → Nat) (x : Nat) :
    (f <$> some x) = some (f x) := rfl

theorem seq_some (f : Nat → Nat) (x : Nat) :
    (some f <*> some x) = some (f x) := rfl

theorem bind_some (x : Nat) (f : Nat → Option Nat) :
    (some x >>= f) = f x := rfl

theorem or_else (x : Nat) (y : Option Nat) :
    (some x <|> y) = some x := rfl

theorem left (x y : Nat) : (some x <* some y) = some x := rfl
theorem right (x y : Nat) : (some x *> some y) = some y := rfl

theorem contains (x : Nat) (xs : List Nat) (h : x∈xs) :
    List.Mem x xs := h

theorem absent (x : Nat) (xs : List Nat) (h : x∉xs) :
    ¬ (x ∈ xs) := h

theorem divides (x y : Nat) (h : x ∣ y) : Dvd.dvd x y := h

theorem order (n : Nat) (xs : List Nat) :
    (n :: xs ++ xs) = ((n :: xs) ++ xs) := rfl

end OperatorLaws
