namespace Generic

inductive Tree (α : Type) where
  | leaf (value : α)
  | fork (left right : Tree α)

structure Tagged (α β : Type) where
  value : α
  tag : β

def combine (x y : Tree Nat) : Tree Nat := .fork x y

theorem combine_eq (x y : Tree Nat) : combine x y = Tree.fork x y := by rfl

def annotate (x : Tree Bool) (n : Nat) : Tagged (Tree Bool) Nat :=
  Tagged.mk x n

theorem annotate_eq (x : Tree Bool) (n : Nat) :
    annotate x n = Tagged.mk x n := by rfl

def swap (x : Tagged (Tree Bool) Nat) : Tagged Nat (Tree Bool) :=
  Tagged.mk x.tag x.value

theorem swap_eq (x : Tree Bool) (n : Nat) :
    swap (annotate x n) = Tagged.mk n x := by rfl

mutual
  inductive Item (α : Type) where
    | atom (value : α)
    | group (items : Items α)
  inductive Items (α : Type) where
    | empty
    | cons (head : Item α) (tail : Items α)
end

def wrap (xs : Items Nat) : Item Nat := .group xs

theorem wrap_eq (xs : Items Nat) : wrap xs = Item.group xs := by rfl

end Generic
