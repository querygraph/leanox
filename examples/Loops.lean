namespace Loops

def sum (xs : List Nat) : Nat := Id.run do
  let mut total := 0
  for x in xs do
    total := total + x
  return total

def firstFive (xs : Array Nat) : Option Nat := do
  let mut total := 0
  let mut count := 0
  for x in xs do
    if x = 0 then continue
    total := total + x
    count := count + 1
    if count = 5 then break
  return total + count

def findZero (xs : List Nat) : Option Nat := do
  for x in xs do
    if x = 0 then return 1
  return 2

def stride (n : Nat) : Nat := Id.run do
  let mut total := 0
  for i in [2:n:3] do
    total := total + i
  return total

def nested (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [:n] do
    if i = 0 then continue
    for j in [1:i] do
      if j = 4 then break
      if i + j = 11 then return s
      s := s + j
    s := s + i
  return s

def adjust (xs : List Nat) : Option Nat := do
  let mut total ← some 0
  for x in xs do
    if x = 7 then none
    if x = 3 then
      total := total + 10
    else
      total ← some (total + x)
    total := total + 1
  return total

def pairs (n : Nat) : Nat := Id.run do
  let mut s := 0
  for (x, y) in [(n, 2), (3, n)] do
    s := s + x * y
  return s

def choose (xs : List Nat) : Nat := Id.run do
  let mut s := 0
  for h : x in xs do
    let _proof := h
    match x with
    | 0 => continue
    | _ => s := s + x
  return s

-- An annotated collection lets Lean select a concrete local iterator.
def via (_it : ForIn.{0,0,0,0} Id.{0} (List Nat) Nat) (n : Nat) : Nat := Id.run do
  let mut acc := n
  for x in ([1,2,3] : List Nat) do
    acc := acc + x
  return acc

def custom (n : Nat) : Nat :=
  via (@ForIn.mk.{0,0,0,0} Id.{0} (List Nat) Nat (fun {_β : Type} _ seed _ => seed)) n

-- With only overloaded numerals the generic list instance is selected
-- before the element type defaults to Nat.
def defaulted (_it : ForIn.{0,0,0,0} Id.{0} (List Nat) Nat) (n : Nat) : Nat := Id.run do
  let mut acc := n
  for x in [1,2,3] do
    acc := acc + x
  return acc

def inferred (n : Nat) : Nat :=
  defaulted (@ForIn.mk.{0,0,0,0} Id.{0} (List Nat) Nat (fun {_β : Type} _ seed _ => seed)) n

end Loops
