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

theorem largeKey (x : Nat) : tagged (marker 18446744073709551617) x = x + 1 := by simp
theorem smallKey (x : Nat) : tagged (marker 42) x = 1 + x := by simp

theorem holdsTest (x : Nat) : Holds x := by simp
theorem blockedTest (x : Nat) : Blocked x = False := by simp
theorem matchesTest (x y : Nat) : Matches x y = (x = y) := by simp

end Shift
