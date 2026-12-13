module

prelude
public import Rules

public section
namespace Shift

theorem nested (x : Nat) : twice x = x + 1 + 1 := by simp

theorem underSum (x y : Nat) : shift x + y = (x + 1) + y := by simp

theorem restricted (x : Nat) : shift x = x + 1 := by simp only [shift_eq]

theorem erased (x : Nat) : shift x = 1 + x := by simp [-shift_eq]

theorem permuted (x y : Nat) : combine x y = combine y x := by simp

end Shift
