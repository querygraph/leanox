def duplicate (xs : List Nat) := List.append xs xs
def alias (n : Nat) := let xs := [n, n]; (duplicate xs, duplicate xs)
def stored := [1844674407370955161600001, 7, 3]
def readStored (n : Nat) := duplicate (n :: stored)
def thrice (n : Nat) := (List.map (Nat.mul n) stored)
def msg := "🌙✓λ"
def captured (x : Nat) (xs : List Nat) := xs.map (fun a => x * a + x)
def makePair (x y : Nat) := (x,y)
def usePair (p : Nat × Nat) := p.1 + p.2

def tuple3 (x y z : Nat) := (x, y, z)
def middle (p : Nat × Nat × Nat) := p.2.1

theorem projectTest : middle (tuple3 13 17 19) = 17 := rfl
theorem aliasTest : (alias 4).1 = [4,4,4,4] := rfl

def sameAs (n : Nat) (xs : List Nat) := xs.map (Nat.beq n)
def bounded (n m : Nat) := Nat.ble n m

inductive Token where
  | mark (n : Nat)
  | just
def marked (ns : List Nat) := ns.map Token.mark
def consWith (n : Nat) (xs : List (List Nat)) := xs.map (@List.cons Nat n)
def pairWith (n : Nat) (xs : List Nat) := xs.map (@Prod.mk Nat Nat n)
