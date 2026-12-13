namespace Series

structure Sample where
  index : Nat
  value : Nat

class Weight (A : Type) where
  weight : A → Nat

def score {A : Type} [Weight A] (x : A) := Weight.weight x

end Series
