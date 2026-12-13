/- Each pair describes one explicit parameter after name resolution.
   A true flag reserves the slot for the supplied value. A false flag
   consumes the next positional value, if available. Extra arguments
   belong to the result function. -/
namespace ArgumentOrder

def place : List (Bool × Nat) → List Nat → List Nat
  | [], xs => xs
  | (true, n) :: rest, xs => n :: place rest xs
  | (false, _) :: _, [] => []
  | (false, _) :: rest, x :: xs => x :: place rest xs

def positional : List (Bool × Nat) → List Nat → List Nat
  | [], xs => xs
  | _ :: _, [] => []
  | (true, _) :: rest, _ :: xs => positional rest xs
  | (false, _) :: rest, x :: xs => x :: positional rest xs

theorem preserves (plan : List (Bool × Nat)) :
    ∀ xs : List Nat, positional plan (place plan xs) = xs := by
  induction plan with
  | nil => intro xs; rfl
  | cons slot rest ih =>
    intro xs
    cases slot with
    | mk reserved n =>
      cases reserved with
      | true => exact ih xs
      | false =>
        cases xs with
        | nil => rfl
        | cons x tail =>
          change x :: positional rest (place rest tail) = x :: tail
          rw [ih tail]

end ArgumentOrder
