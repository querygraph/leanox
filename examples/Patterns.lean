namespace Patterns

inductive NoCases
structure Token

def impossible (v : NoCases) : Token := nomatch v
def token : Token := Token.mk

theorem token_eq : token = Token.mk := rfl

inductive Shape where
  | point
  | segment (x y : Nat)
  | triangle (x y z : Nat)

def first : Shape → Nat
  | .segment x .. | .triangle x .. => x
  | .point => 0

def total : Shape → Nat := fun
  | .point | .segment .. => 0
  | s@(.triangle _ y z) => first s + y + z

def twice (n : Nat) : Nat := total (.triangle n n 0)

def addPairs (ps : List (Nat × Nat)) : Nat :=
  ps.foldl (fun sum (x,y) => sum + x + y) 0

def reorder (p : Nat × Nat) : Nat :=
  let (a,b) := p
  (· - ·) b a

def sum (xs : List Nat) : Nat := xs.foldl (· + ·) 0

def increments (xs : List Nat) : List Nat := xs.map (· + 1)

def swap (p : Nat × Nat) : Nat × Nat := ((·.2, ·.1) p p)

def calls (f : Nat → Nat) (n : Nat) : Nat := f n

def nested (n : Nat) : Nat := (calls (· + 2) ·) n

def pick (x : Option Nat) : Option Nat := do
  match x with
  | some 0 | none => return 7
  | some y => return y

theorem aliases (x : Nat) : twice x = x + x := rfl
theorem fields : swap (7, 2) = (2, 7) := rfl
theorem skipped : first (.triangle 3 4 5) = 3 := rfl
theorem nestedScope : nested 7 = 9 := rfl
theorem anonymous : sum [1,2,4] = 7 := rfl
theorem groups : pick (some 0) = some 7 := rfl

end Patterns
