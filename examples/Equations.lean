def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

def sumDown (n acc : Nat) : Nat :=
  match n with
  | 0 => acc
  | k + 1 => sumDown k (acc + k + 1)

def reverseInto : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc => reverseInto xs (x :: acc)

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

def zipSum : List Nat → List Nat → List Nat
  | x :: xs, y :: ys => (x + y) :: zipSum xs ys
  | _, _ => []

def takeSecond : List Nat → Nat
  | _ :: y :: _ => y
  | _ => 0

def isSmall : Nat → Bool
  | 0 => .true
  | 1 => .true
  | _ => .false

inductive Branches where
  | leaf (n : Nat)
  | fork (left right : Branches)

def weight : Branches → Nat
  | .leaf n => n
  | .fork left right => weight left + weight right

def treeExample : Branches := .fork (.leaf 20) (.fork (.leaf 10) (.leaf 12))

theorem factorialFive : factorial 5 = 120 := by rfl
theorem sumDownTen : sumDown 10 0 = 55 := by rfl
theorem reverseTest : reverseInto [1,2,3] [] = [3,2,1] := by rfl
theorem sumTest : sumList [1,2,3,4] = 10 := by rfl
theorem zipTest : zipSum [1,2,3] [4,5] = [5,7] := by rfl
theorem secondTest : takeSecond [0,7,9] = 7 := by rfl
theorem secondEmpty : takeSecond [] = 0 := by rfl
theorem smallTrue : isSmall 1 = .true := by rfl
theorem smallFalse : isSmall 2 = .false := by rfl
theorem weightTest : weight treeExample = 42 := by rfl

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

theorem fibTen : fib 10 = 55 := by rfl

inductive VecNat : Nat → Type where
  | nil : VecNat Nat.zero
  | cons (n : Nat) (x : Nat) (xs : VecNat n) : VecNat (Nat.succ n)

def vecSum (n : Nat) (xs : VecNat n) : Nat :=
  match xs with
  | .nil => 0
  | .cons k x tail => x + vecSum k tail

theorem vecTest : vecSum 2 (.cons 1 7 (.cons 0 9 .nil)) = 16 := by rfl

inductive InfShape where
  | stop
  | more (subtree : Nat → InfShape)

def leftHeight : InfShape → Nat
  | .stop => 0
  | .more f => 1 + leftHeight (f 0)

theorem heightTest : leftHeight (.more (fun _ => .more (fun _ => .stop))) = 2 := rfl

def third : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | n + 3 => 1 + third n

theorem thirdTest : third 16 = 5 := by rfl

def decideNat (x y : Nat) : Bool :=
  match x with
  | 0 =>
    match y with
    | 0 => .true
    | _ => .false
  | _ => .false

theorem decideTest : decideNat 0 0 = .true := by rfl

def treeWeight : Nat := weight treeExample
def vectorPair (x y : Nat) : Nat := vecSum 2 (.cons 1 x (.cons 0 y .nil))
def shapeHeight : Nat := leftHeight (.more (fun _ => .more (fun _ => .stop)))
def incrementAll : List Nat → List Nat
  | [] => []
  | x :: xs => (x + 1) :: incrementAll xs

def twiceApply (f : Nat → Nat) (x : Nat) : Nat := f (f x)
def addTwice (a b : Nat) : Nat := twiceApply (Nat.add a) b
theorem twiceApplyCheck : addTwice 5 3 = 13 := rfl
