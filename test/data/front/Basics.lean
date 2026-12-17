inductive Color where
  | red | green | blue
deriving Repr, DecidableEq

def Color.next : Color → Color
  | .red => .green
  | .green => .blue
  | .blue => .red

structure Point where
  x : Nat
  y : Nat
deriving Repr

def Point.add (p q : Point) : Point := ⟨p.x + q.x, p.y + q.y⟩

theorem next3 (c : Color) : c.next.next.next = c := by cases c <;> rfl

def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

theorem sum_append (a b : List Nat) : sum (a ++ b) = sum a + sum b := by
  induction a with
  | nil => simp [sum]
  | cons x xs ih => simp [sum, ih, Nat.add_assoc]

#eval Color.red.next
#eval (Point.add ⟨1, 2⟩ ⟨3, 4⟩)
#eval sum [1, 2, 3]
namespace Geo
class Area (α : Type) where
  area : α → Nat

structure Rect where
  w : Nat
  h : Nat
deriving Repr, BEq

structure Square extends Rect where
  side : Nat
deriving Repr

instance : Area Rect := ⟨fun r => r.w * r.h⟩

def total [Area α] (xs : List α) : Nat := xs.foldl (fun acc x => acc + Area.area x) 0
end Geo

open Geo in
#eval total [Rect.mk 2 3, Rect.mk 4 5]

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

def gcd' (a b : Nat) : Nat :=
  if h : b = 0 then a else gcd' b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

mutual
def isEven : Nat → Bool
  | 0 => true
  | n + 1 => isOdd n
def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => isEven n
end

inductive Tree where
  | node : String → List Tree → Tree

def Tree.size : Tree → Nat
  | .node _ ts => 1 + (ts.map Tree.size).sum

-- Substituting for the family parameter leaves a beta redex in
-- the type of the recursive field, as it does in a dependent map.
inductive Entry (value : Nat → Bool → Type) where
  | mk (key : Nat) (flag : Bool) (item : value key flag)

inductive Branch where
  | leaf
  | node (child : Entry fun _ _ => Branch)

macro "twice! " e:term : term => `($e + $e)
notation:65 a " ⊕⊕ " b => a * 10 + b

theorem small : 2 + 2 = 4 := by decide
theorem lin (x y : Nat) (h : x < y) : x + 1 ≤ y := by omega

#eval fib 15
#eval gcd' 48 18
#eval isEven 10
#eval (Tree.node "a" [.node "b" [], .node "c" [.node "d" []]]).size
#eval twice! 21
#eval 3 ⊕⊕ 4
#print axioms lin
#check @Tree.rec
#check @Branch.rec

-- An inductive type whose indices are behind a definition. Lean's kernel
-- reduces the type to whnf before counting indices (Mathlib's
-- ObjectProperty.ofObj).
universe u
abbrev Family (C : Type u) : Type u := C → Prop
inductive ofObj {C : Type u} {ι : Type} (X : ι → C) : Family C
  | mk (i : ι) : ofObj X (X i)
def Rel (α : Type) : Type := α → α → Prop
inductive Le : Rel Nat
  | refl (n : Nat) : Le n n
  | step {n m : Nat} : Le n m → Le n (m+1)
#check @ofObj.rec
#check @Le.rec
