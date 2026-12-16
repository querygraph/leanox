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

universe u v

def exchange {α : Type u} {β : Type v} (x : α) (y : β) : β × α := (y, x)

theorem exchange_eq {α : Type u} {β : Type v} (x : α) (y : β) :
    exchange x y = (y, x) := by rfl

def duplicate {α : Type} (x : Tree α) : Tree α := .fork x x

theorem duplicate_eq {α : Type} (x : Tree α) :
    duplicate x = Tree.fork x x := by rfl

def absent (α : Type) : Option α := none

theorem absent_eq (α : Type) : absent α = none := by rfl

def mark (flag : Bool) {α : Type} (value : α) : Tagged α Bool :=
  Tagged.mk value flag

theorem mark_eq (flag : Bool) {α : Type} (value : α) :
    mark flag value = Tagged.mk value flag := by rfl

def compose {α β γ : Type} (f : β → γ) (g : α → β) : Option (α → γ) :=
  some (fun x => f (g x))

theorem compose_eq {α β γ : Type} (f : β → γ) (g : α → β) :
    compose f g = some (fun x => f (g x)) := by rfl

def foldPair {α β : Type} (step : α → β → α) (init : α) (x y : β) : α :=
  step (step init x) y

theorem foldPair_eq {α β : Type} (step : α → β → α) (init : α) (x y : β) :
    foldPair step init x y = step (step init x) y := by rfl

end Generic
