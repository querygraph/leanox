namespace Defaults

structure Window where
  high : Nat := low + width
  low : Nat := 10
  width : Nat := 4
  scale := 2
  title : String := "example"
deriving Inhabited

def automatic : Window := default
def configured (low : Nat) : Window := { low, width := 7 }
def shifted (w : Window) (byValue : Nat) := { w with low := w.low + byValue }
def bounds (n : Nat) :=
  let w := configured n
  let moved := shifted w 2
  [automatic.high, w.low, w.high, moved.low, moved.high]

theorem keepsHigh (w : Window) (n : Nat) : (shifted w n).high = w.high := rfl
theorem forwardDefault : ({} : Window).high = 14 := rfl
theorem explicitOverride : ({ high := 40 : Window }).high = 40 := rfl
theorem usesOverride (n : Nat) : (configured n).high = n + 7 := rfl

inductive Slot (α : Type u) where
  | full (x : α)
  | empty
deriving Inhabited, DecidableEq

theorem noAssumption (α : Type u) : (default : Slot α) = .empty := rfl
def vacant (n : Nat) := decide (Slot.full n = (default : Slot Nat))

structure Pairing (α : Type u) (β : Type v) where
  item : α
  others : List β
deriving Inhabited

def first {α : Type u} [Inhabited α] (β : Type v) : α :=
  (default : Pairing α β).item

theorem firstDefault {α : Type u} [Inhabited α] (β : Type v) :
    (default : α) = first β := rfl

inductive Chain where
  | more (x : Chain)
  | stop (n : Nat)
deriving Inhabited

theorem nextConstructor : (default : Chain) = Chain.stop 0 := rfl

end Defaults

namespace Defaults

structure Offset where
  finalPos := start + size
  start : Nat := 3
  size : Nat := 4
  twice := finalPos + finalPos

theorem inferredForward : ({ start := 10 : Offset }).twice = 28 := rfl

structure Stamp where
  counter := 3
deriving Inhabited, DecidableEq

structure Position where
  column := 7
deriving Inhabited, DecidableEq

structure Location where
  pos : Position
  stamp : Stamp
deriving Inhabited, DecidableEq

theorem nested : (default : Location).pos.column = 7 := rfl
theorem separate : (default : Location) ≠ Location.mk (Position.mk 0) default := by decide

def emptyList : List Nat := {}
theorem emptyListValue : emptyList = [] := rfl

end Defaults
