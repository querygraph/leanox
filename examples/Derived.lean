namespace Derived

inductive Tree (α : Type) where
  | empty
  | item (x : α)
  | pair (a b : Tree α)
deriving DecidableEq

def same {α : Type} [DecidableEq α] (a b : Tree α) := decide (a = b)

def compareLeaves (a b : Nat) :=
  same (Tree.pair (.item a) .empty) (Tree.pair (.item b) .empty)

theorem identical : compareLeaves 5 5 = true := by decide
theorem different : compareLeaves 5 6 = false := by decide
theorem differentTags : Tree.item 1 ≠ .empty := by decide

structure Point where
  x : Nat
  y : Nat
deriving DecidableEq

def comparePoints (x y : Nat) := decide (Point.mk x y = Point.mk x x)
theorem secondField : comparePoints 1 2 = false := by decide

inductive Shade where
  | dark
  | light
deriving DecidableEq

def compareShade (x y : Shade) := decide (x = y)
theorem disjoint (h : Shade.dark = Shade.light) : False := by contradiction
end Derived
