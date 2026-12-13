universe u v

namespace Sections

structure Box (A : Type u) : Type u where
  value : A

section Values
variable {A : Type u} (x : A)
variable {B : Type v} (f : A → B)

def wrap : Box A := { value := x }

def mapped : Box B := { value := f x }

theorem unwrap : (wrap x).value = x := rfl

section
variable [addition : Add A]
def twice := x + x
theorem twiceEq : twice x = x + x := rfl
omit addition
theorem noAdd : x = x := rfl
end

end Values

section Proof
variable (p : Prop) (h : p)
include h

theorem given : p := h

omit h
theorem identity : p → p := by intro hp; exact hp

end Proof

def demo (n : Nat) := (mapped n Nat.succ).value + twice n
theorem demoResult : demo 7 = 22 := by rfl
theorem recovered : 1 = 1 := given (1 = 1) rfl

end Sections
