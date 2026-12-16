import Lean.Elab.BuiltinCommand
import Lean.Elab.Tactic.Simp

namespace Arithmetic

def shift (n : Nat) := n + 1

section
variable (n : Nat)

theorem shift_zero : shift (0 + n) = n + 1 := by
  simp only [shift, Nat.zero_add]

end
end Arithmetic

export Arithmetic (shift)
open Arithmetic (shift_zero) in
example (n : Nat) : shift (0 + n) = n + 1 := by
  simp only [shift_zero]

example (n : Nat) (h : shift (0 + n) = 4) : n + 1 = 4 := by
  simp only [Arithmetic.shift_zero] at h
  exact h

#reduce shift 41
