/- Model of a compacted chunk with a known set of pointer slots.
   Offsets are unbounded natural numbers. -/
namespace Relocation

inductive Slot where
  | scalar (value : Nat)
  | pointer (offset : Nat)

def shift (base : Nat) : Slot → Slot
  | .scalar value => .scalar value
  | .pointer offset => .pointer (base + offset)

def relocate (base : Nat) : List Slot → List Slot
  | [] => []
  | x :: xs => shift base x :: relocate base xs

theorem plusAssoc (a b c : Nat) : (a + b) + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change Nat.succ ((a + b) + k) = Nat.succ (a + (b + k))
    rw [ih]

theorem shiftTwice (base start : Nat) (x : Slot) :
    shift (base + start) x = shift base (shift start x) := by
  cases x with
  | scalar value => rfl
  | pointer offset =>
    change Slot.pointer ((base + start) + offset) = Slot.pointer (base + (start + offset))
    rw [plusAssoc base start offset]

/- Fixing addresses in one parallel pass at the final origin agrees
   with first placing the chunk in its file and then rebasing the file. -/
theorem relocateOnce (base start : Nat) (xs : List Slot) :
    relocate (base + start) xs = relocate base (relocate start xs) := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    change shift (base + start) x :: relocate (base + start) tail =
      shift base (shift start x) :: relocate base (relocate start tail)
    rw [shiftTwice base start x, ih]

end Relocation
