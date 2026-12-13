/- Check that different ways of spelling a name select the same
   declaration, including in recursive definitions and proofs. -/
namespace Resolution

namespace Engine

@[inline] protected def step (x : Nat) := x + 1

protected def size.{u} {α : Type u} : List α → Nat
  | [] => 0
  | _ :: xs => Engine.step (Engine.size xs)

def start := 12
def stop := 21

inductive Choice where
  | first
  | second (x : Nat)

end Engine

namespace API
export Engine (step size start Choice)
end API

open Engine (step size) in
theorem next.{u} {α : Type u} (x : α) (xs : List α) :
    size (x :: xs) = step (size xs) := rfl

open Engine renaming size → count, step -> advance in
set_option autoImplicit false in
def total (xs : List Nat) := advance (count xs)

open Engine hiding stop in
def lower := start

open API (size) in
theorem throughExport (xs : List Nat) : total xs = API.step (size xs) := rfl

open Engine renaming Choice → Pick in
def choose : Pick → Nat
  | Pick.first => 0
  | Pick.second n => n

open Engine.Choice renaming first → zeroChoice, second → valueChoice in
def chooseAgain : Engine.Choice → Nat
  | zeroChoice => 0
  | valueChoice n => n

theorem sameCases (c : Engine.Choice) : chooseAgain c = choose c := by
  cases c with
  | first => rfl
  | second n => rfl

open Engine renaming step → increase in
theorem canonical : ``increase = `Resolution.Engine.step := rfl

section
variable (p : Prop) (h : p)
include h in
theorem given : p := h
include h
omit h in
theorem unchanged : p → p := fun x => x
theorem stillGiven : p := h
end

theorem useGiven : 1 = 1 := given (1 = 1) rfl
theorem useOmit : 1 = 1 := unchanged (1 = 1) rfl
theorem restored : 1 = 1 := stillGiven (1 = 1) rfl

structure Packet {α : Type} (β : Type) where
  key : α
  data : β

/-- A two-field packet with an implicit key type. -/
add_decl_doc Packet

def create (n : Nat) : Packet (α := Nat) Bool := ⟨n, true⟩
theorem keyCorrect (n : Nat) : (create n).key = n := rfl

inductive Box {α : Type} [Inhabited α] where
  | wrap (x : α)

def boxed (n : Nat) : Box (α := Nat) := Box.wrap n
theorem wrapValue : boxed 9 = Box.wrap 9 := rfl

section
variable {α : Type u} {β : Type v}
set_option autoImplicit false
def first (a : α) (_b : β) := a
theorem first_eq (a : α) (b : β) : first a b = a := rfl
end

def autoAgain (x : α) := x
theorem test : total [1,2,3] = 4 := rfl

end Resolution
