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

-- Prefer the heterogeneous instance when one is available.
instance boolDivNat : HDiv Bool Nat Bool where
  hDiv b _ := b

theorem mixed_div (b : Bool) (n : Nat) : b / n = b := rfl

-- In the homogeneous case the other operand fixes the numeral's type.
inductive UnitDiv where
  | val

instance unitZero : OfNat UnitDiv 0 where
  ofNat := UnitDiv.val

instance unitDiv : Div UnitDiv where
  div x _ := x

theorem typed_denominator (x : UnitDiv) : x / 0 = x := rfl
theorem typed_numerator (x : UnitDiv) : 0 / x = UnitDiv.val := rfl

end OperatorLaws
