module

prelude
public import Init.Data.Nat.Basic

public section
namespace Shift

-- The hidden definition alone does not let an importer reduce shift.
def shift (x : Nat) := 1 + x

@[simp 1100] theorem shift_eq (x : Nat) : shift x = x + 1 := Nat.add_comm 1 x

-- The first rule wins the tie, even with the lower-priority rule last.
@[simp 1100] theorem samePriority (x : Nat) : shift x = 1 + x := Eq.refl (1 + x)
@[simp] theorem fallback (x : Nat) : shift x = 1 + x := Eq.refl (1 + x)

@[simp, expose] def twice (x : Nat) := shift (shift x)

def hidden (x : Nat) := 1 + x
@[simp] private theorem hidden_eq (x : Nat) : hidden x = x + 1 := Nat.add_comm 1 x

def combine (x y : Nat) := x + y
@[simp] theorem swap (x y : Nat) : combine x y = combine y x := Nat.add_comm x y

-- This path includes a nested application and an unboxed or boxed
-- natural, depending on the argument. The definitions stay hidden.
def marker (n : Nat) := n
def tagged (_tag x : Nat) := 1 + x

@[simp] theorem taggedBig (x : Nat) :
    tagged (marker 18446744073709551617) x = x + 1 := Nat.add_comm 1 x
@[simp] theorem taggedSmall (x : Nat) :
    tagged (marker 42) x = 1 + x := Eq.refl (1 + x)

def Holds (x : Nat) : Prop := x = x
@[simp] theorem holds (x : Nat) : Holds x := Eq.refl x

def Blocked (_x : Nat) : Prop := False
@[simp] theorem blocked (x : Nat) : ¬ Blocked x := fun h => h

def Matches (x y : Nat) : Prop := x = y
@[simp] theorem matches_iff (x y : Nat) : Matches x y ↔ x = y :=
  Iff.intro (fun h => h) (fun h => h)

end Shift
