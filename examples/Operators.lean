namespace Operators

def step (n : Nat) : Option Nat := if n == 0 then none else some (n + 1)

def mapped (n : Nat) : Option Nat := (· + 2) <$> step n
def pipeline (n : Nat) : Option Nat := step n >>= step >>= fun x => some (x + n)
def backwards (n : Nat) : Option Nat := step =<< step n
def applyBoth (n : Nat) : Option Nat := Nat.add <$> step n <*> step (n + 1)
def keepFirst (n : Nat) : Option Nat := step (n + 3) <* step n
def keepLast (n : Nat) : Option Nat := step n *> step (n + 3)
def fallback (n : Nat) : Option Nat := step n <|> some 42
def composed (n : Nat) : Option Nat := (step >=> step) n
def reversed (n : Nat) : Option Nat := (step <=< step) n
def flags (n : Nat) : Option Bool := some (n == 0) <||> some false <&&> none
def shifts (n : Nat) : Nat := n <<< 2 + n >>> 1
def mappedList (n : Nat) : List Nat := Nat.succ <$> [n, n + 1]
def empty : List Nat := ∅

-- Evaluating the unused branch eagerly would exceed the runtime power limit.
def lazyAlt (n : Nat) : Option Nat := some n <|> some (2 ^ 1000000000)
def lazySeq (n : Nat) : Option Nat := (none : Option Nat) *> some (n ^ 1000000000)
def lazyAnd (n : Nat) : Option Bool := some false <&&> some (n ^ 1000000000 == 3)
def lazyOr (n : Nat) : Option Bool := some true <||> some (n ^ 1000000000 == 3)

structure Offset where
  amount : Nat

instance : CoeFun Offset (fun _ => Nat → Nat) where
  coe r x := x + r.amount

abbrev Action := Nat → Nat

instance : AndThen Action where
  andThen a b := fun x => b () (a x)

def run (n : Nat) : Nat :=
  let f : Offset := ⟨n⟩
  let start : Action := id
  let more : Action := fun x => f x
  (start >> more >> more) 2

end Operators
