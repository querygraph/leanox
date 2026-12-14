/- The checker reads only as far as the selected cell. The suffix may
   be opaque. This proves the equation used on a successful lookup,
   independently of how the OxCaml cache stores the exposed prefix. -/
namespace Leanox

theorem lookup_prefix {α : Type u} [Inhabited α] (prefixCells : List α)
    (x : α) (tail : List α) :
    List.get!Internal (prefixCells ++ x :: tail) prefixCells.length = x := by
  induction prefixCells with
  | nil => rfl
  | cons _ _ ih => exact ih

end Leanox
