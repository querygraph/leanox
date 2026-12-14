/- The checker reads only as far as the selected cell. The suffix may
   be opaque. This proves the equation used on a successful lookup,
   independently of how the OxCaml cache stores the exposed prefix. -/
namespace Leanox

theorem lookup_prefix {α : Type u} [Inhabited α] (prefixCells : List α)
    (x : α) (tail : List α) :
    List.get!Internal (prefixCells ++ x :: tail) prefixCells.length = x ∧
    List.get?Internal (prefixCells ++ x :: tail) prefixCells.length = some x ∧
    (∀ h, List.get (prefixCells ++ x :: tail) ⟨prefixCells.length, h⟩ = x) ∧
    List.concat prefixCells x = prefixCells ++ [x] := by
  induction prefixCells with
  | nil => exact ⟨rfl, rfl, fun _ => rfl, rfl⟩
  | cons a l ih =>
    exact ⟨ih.1, ih.2.1, fun h => ih.2.2.1 (Nat.le_of_succ_le_succ h),
      congrArg (List.cons a) ih.2.2.2⟩

/-- A write at the end of a known prefix changes just that cell.
    Writing beyond a complete list leaves the list unchanged. -/
theorem update_prefix {α : Type u} (xs : List α) (x y : α) (tail : List α) (n : Nat) :
    (xs ++ x :: tail).set xs.length y = xs ++ y :: tail ∧
    xs.set (n + xs.length) y = xs ∧
    (xs ++ tail).length = tail.length + xs.length := by
  induction xs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons a xs ih =>
    exact ⟨congrArg (List.cons a) ih.1, congrArg (List.cons a) ih.2.1,
      congrArg Nat.succ ih.2.2⟩

/-- Exercise the full path from a string literal to an indexed digit. -/
private def digits (s : String) : List Nat :=
  s.toList.filterMap fun c =>
    if c.isDigit then some (c.toNat - '0'.toNat) else none

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem last_digit :
    (digits "row 0,1,2,3,4,5,6,7,8,9; \
             row 0,1,2,3,4,5,6,7,8,9; \
             row 0,1,2,3,4,5,6,7,8,9; \
             row 0,1,2,3,4,5,6,7,8,9; \
             row 0,1,2,3,4,5,6,7,8,9; \
             row 0,1,2,3,4,5,6,7,8,9; \
             row 0,1,2,3,4,5,6,7,8,9; \
             row 0,1,2,3,4,5,6,7,8,9").getD 79 0 = 9 := by
  decide

end Leanox
