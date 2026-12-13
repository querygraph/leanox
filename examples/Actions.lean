namespace Actions

def positive (n : Nat) : Option Nat :=
  if n = 0 then none else some n

def compute (x y : Nat) : Option Nat := do
  let a ← positive x
  unless (← positive y) = 1 do return 99
  if a = 3 then return 7
  let total := a + (← positive y)
  return total

def run (x y : Nat) := (compute x y).getD 500

def combine (x y : Option Nat) : Option Nat := do
  return (← x) + (← y)

def typed (n : Nat) : Option Nat := do
  let x : Nat ← pure n
  let y ← some (x + 1)
  pure (x + y)

def checked (n : Nat) : Option Unit := do
  let _ ← positive n
  return

def sequence (x : Nat) : Option Nat := do
  checked x
  return x

theorem success : run 4 1 = 5 := rfl
theorem shortCircuit : run 3 1 = 7 := rfl
theorem fallback : run 3 2 = 99 := rfl
theorem failure : run 4 0 = 500 := rfl
theorem lifted : combine (some 3) (some 2) = some 5 := rfl
theorem inferred : typed 6 = some 13 := rfl
theorem failedCheck : sequence 0 = none := rfl

def twice {m : Type → Type} [Monad m] (act : m Nat) : m Nat := do
  let x ← act
  let y ← act
  return x + y

def double (n : Nat) := (twice (positive n)).getD 17

def tagged (n : Nat) : Except Nat Nat :=
  if n = 0 then .error 42 else .ok n

def combineErrors (x y : Nat) : Except Nat Nat := do
  return (← tagged x) + (← tagged y)

def recovered (x y : Nat) : Nat :=
  match combineErrors x y with
  | .error code => code
  | .ok n => n

def identity (x : Nat) : Id Nat := do
  let k ← pure x
  return k + 3

def select (x : Nat) : Option Nat := do
  if x = 0 then
    return 8
  else
    let y ← positive x
    return y + 2

def onMatch (x : Nat) : Option Nat := do
  match ← positive x with
  | 1 => return 4
  | n => return n + 2

def pairIfPositive (x y : Nat) : Option (Nat × Nat) := do
  let a ← positive x
  return (a, y)

def unpack (x y : Nat) : Option Nat := do
  let (a, b) ← pairIfPositive x y
  if a != b then return a + b
  return 0

def headOr (xs : List Nat) : Option Nat := do
  let x :: _ := xs | return 42
  return x

def ifPair (p : Option (Nat × Nat)) : Nat :=
  if let some (x, y) := p then x + y else 17

def bindHead (xs : Option (List Nat)) : Option Nat := do
  if let h :: _ ← xs then return h
  return 42

def updateIf (n : Nat) : Option Nat := do
  let mut result := 1
  if let some x := positive n then
    result := x + 2
  else
    result := 8
  return result + 1

def liftedIf (n : Nat) : Option Nat := do
  let x := if let some v := (← some (positive n)) then v else 9
  return x + 1

theorem ifPairHit : ifPair (some (3, 6)) = 9 := rfl
theorem ifPairMiss : ifPair none = 17 := rfl
theorem headHit : bindHead (some [4, 7]) = some 4 := rfl
theorem headMiss : bindHead (some []) = some 42 := rfl
theorem headFailure : bindHead none = none := rfl
theorem updateHit : updateIf 5 = some 8 := rfl
theorem updateMiss : updateIf 0 = some 9 := rfl
theorem liftedHit : liftedIf 3 = some 4 := rfl
theorem liftedMiss : liftedIf 0 = some 10 := rfl

def requireHead (x : Nat) : Option Nat := do
  let some a ← some (positive x) | return 43
  return a + 2

-- The optimizer must respect the locally supplied Bind implementation.
abbrev discardBind : Bind Option.{0} where
  bind _ _ := none

def custom [Bind Option.{0}] (n : Nat) : Option Nat := do
  let x ← some n
  return x + 1

def skipped (n : Nat) := (@custom discardBind n).getD 88
theorem supplied : skipped 5 = 88 := rfl

def lazyDefault (n : Nat) := (some n).getD (2 ^ 1000000000)

theorem distinct : unpack 2 3 = some 5 := rfl
theorem same : unpack 4 4 = some 0 := rfl
theorem empty : headOr [] = some 42 := rfl
theorem nonempty : headOr [9, 2] = some 9 := rfl
theorem missing : requireHead 0 = some 43 := rfl
theorem present : requireHead 7 = some 9 := rfl
theorem compared : (3 == 3) = true := rfl
theorem generic : double 6 = 12 := rfl
theorem stopped : recovered 0 17 = 42 := rfl
theorem successId : Id.run (identity 3) = 6 := rfl
theorem left : select 0 = some 8 := rfl
theorem right : select 3 = some 5 := rfl
theorem matched : onMatch 1 = some 4 := rfl

end Actions

namespace Order

class Rank (α : Type) where
  rank : α → Nat

instance concrete : Rank Nat where
  rank n := n

instance lists {α : Type} : Rank (List α) where
  rank xs := xs.length

-- A newer wildcard comes after the more specific matches at the same priority.
instance generic {α : Type} : Rank α where
  rank _ := 0

def selected (x : Nat) := Rank.rank x + Rank.rank [x,x]
theorem specific : selected 5 = 7 := rfl

end Order

def fromValue (x : Nat) := x + 1
namespace Foreign
def fromValue (x : Bool) := if x then 7 else 9
end Foreign
open Foreign
theorem natInput : fromValue 3 = 4 := rfl
theorem boolInput : fromValue true = 7 := rfl
