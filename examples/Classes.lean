structure Tagged.{u} (A : Type u) : Type u where
  value : A
  count : Nat

class Scale.{u} (A : Type u) : Type u where
  scale : Nat → A → A

instance scaleNat : Scale Nat where
  scale k x := k * x

instance scaleList.{u} {A : Type u} [Scale A] : Scale (List A) where
  scale k xs := xs.map (Scale.scale k)

def scaled.{u} {A : Type u} [Scale A] (k : Nat) (xs : List A) : List A :=
  Scale.scale k xs

def timesThree (xs : List Nat) := scaled 3 xs

def tagged (n : Nat) : Tagged Nat := { count := 1, value := n }

def weighted (n k : Nat) : Nat :=
  let x := tagged n; Scale.scale k x.value + x.count

def genericSum.{u} {A : Type u} [Add A] [Zero A] (xs : List A) : A := xs.sum

def joined.{u} {A : Type u} (xs : List A) (ys : List A) := xs ++ ys

def numberAfter (_k : Nat) {A : Type} [Add A] (x : A) : A := x + x

def sumSquaresInput (xs : List Nat) : Nat :=
  (xs.map (fun x => x * x)).sum

def foldSquares (xs : List Nat) : Nat :=
  xs.foldl (fun acc x => acc + x * x) 0

def invertOrder (xs : List Nat) := xs.reverse.map (fun n => 10 - n)

def emptyInput : List Nat := List.nil

def explicitNumber : Nat := OfNat.ofNat 42

def escaped : String := "a\n\xE9\u03bb\" -- /- def\
  b"

theorem scaledTest : timesThree [1,2,3] = [3,6,9] := rfl
theorem weightedTest : weighted 7 6 = 43 := rfl
theorem joinedTest : joined [1,2] [3] = [1,2,3] := rfl
theorem genericTest : genericSum [4,5] = 9 := rfl
theorem afterTest : numberAfter 2 3 = 6 := rfl
theorem foldTest : foldSquares [2,3] = 13 := rfl
theorem mapTest : sumSquaresInput [2,3] = 13 := rfl
theorem invertTest : invertOrder [1,2,3] = [7,8,9] := rfl
theorem escapedTest : escaped = "a\néλ\" -- /- defb" := rfl
theorem numberTest : explicitNumber = 42 := rfl

def firstTag := tagged 42
theorem globalReceiver : firstTag.value = 42 := rfl

def repeatAdd (n : Nat) {A : Type} [Add A] (x : A) : A :=
  match n with
  | 0 => x
  | k + 1 => x + repeatAdd k x

theorem repeatTest : repeatAdd 4 7 = 35 := rfl

-- A later instance is visible only after its own declaration.
def beforeOverride (x y : Nat) := x + y
instance multiplyInstead : Add Nat where
  add := Nat.mul
def afterOverride (x y : Nat) := x + y
theorem beforeTest : beforeOverride 2 3 = 5 := rfl
theorem afterOverrideTest : afterOverride 2 3 = 6 := rfl
