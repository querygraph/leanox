namespace Helpers

def transform (f : List Nat → Nat) (xs : List Nat) : Nat :=
  go xs []
where
  go
    | [], acc => f acc.reverse
    | [x], acc => f (x :: acc).reverse
    | x :: tail, acc => go tail (x :: acc)

def pack (base : Nat) (xs : List Nat) : Nat :=
  transform (fun ys => encode ys 0) xs
where
  encode : List Nat → Nat → Nat
    | [], acc => acc
    | x :: rest, acc => encode rest (base * acc + x)

def affine (scale offset n : Nat) := finish n where
  finish (x : Nat) := mul x + offset
  mul (x : Nat) := x * scale

def indexed (base n : Nat) : Nat :=
  let increment := base + 1
  let rec loop : Nat → Nat → Nat
    | 0, total => total
    | k+1, total => loop k (total + increment)
  loop n 0

def maybe (seed : Nat) (xs : List Nat) : Option Nat := do
  let rec loop : List Nat → Option Nat
    | [] => some seed
    | x :: tail => if x == 0 then none else loop tail
  loop xs

def fallback.{u} {α : Type u} (d : α) (xs : List α) : α :=
  go xs
where
  go : List α → α
    | [] => d
    | x :: _ => x

def defaultNat (xs : List Nat) := fallback 42 xs

def nested (x : Nat) : Nat :=
  let rec plus (y : Nat) : Nat :=
    let rec twice (z : Nat) : Nat := z + z
    twice y + x
  plus x

def count (xs : List Nat) : Nat :=
  go xs 0
where
  go
    | [], acc => acc
    | _ :: rest, acc => go rest (acc+1)

def named (n : Nat) := add (inc := n) 7 where
  add (i : Nat) (inc := 1) : Nat := i + inc

theorem dependent (x y : Nat) (h : x = y) : y = x :=
  symm
where
  symm : y = x := Eq.symm h

theorem indexedValue : indexed 4 6 = 30 := rfl
theorem fallbackValue : fallback.go 42 [7,8] = 7 := rfl
theorem affineValue : affine.finish 4 3 9 = 39 := rfl
theorem liftedLoop : indexed.loop 5 6 0 = 30 := rfl
theorem namedValue : named 8 = 15 := rfl
theorem nestedValue : nested.plus.twice 5 = 10 := rfl
theorem packed : pack 10 [1,2,3] = 123 := rfl

def shadow (n : Nat) := first n where
  first (second : Nat) := second
  second (x : Nat) := first x + 1

def singleLine (n : Nat) := let rec go (x : Nat) := x + 1; go n

def outer (z : Nat) := f z where
  f (x : Nat) := let rec h (k : Nat) := k + x + z; h 1

def compare [BEq α] (x : α) (xs : List α) : Bool :=
  contains xs
where
  contains : List α → Bool
    | [] => false
    | y :: tail => if x == y then true else contains tail

def compareNat (x : Nat) (xs : List Nat) := compare x xs

theorem shadowTest : shadow 2 = 2 := rfl
theorem forwardTest : shadow.second 8 = 9 := rfl
theorem nestedTest : outer.f.h 2 3 4 = 9 := rfl
theorem compareTest : compareNat 5 [4,5,6] = true := rfl

def inferred {α : Type} (f : α → α) (a : α) := go a where
  go (y : α) := f y

theorem inferredTest : inferred.go Nat.succ 2 = 3 := rfl

def shifted (inc n seed : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc * 2 + 3
    | k+1, acc => go k (acc + inc)
  go n seed

def changing (n seed : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k+1, acc => go k (acc + k)
  go n seed

def doubling (n seed : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k+1, acc => go k (acc + acc)
  go n seed

def rolling (mult modulus n seed : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k+1, acc => go k ((acc * mult + k) % modulus)
  go n seed

end Helpers
