import Lean.Elab.Tactic.Grind

namespace Work

-- A lookup in either half of a split batch sees the original job.
theorem lookup_split (job left right : Nat → Nat) (cut n : Nat)
    (hl : ∀ i, i < cut → left i = job i)
    (hr : ∀ i, i < n - cut → right i = job (cut + i))
    (i : Nat) (hi : i < n) :
    (if i < cut then left i else right (i - cut)) = job i := by
  grind

-- A ticket that identifies its job cannot occur on both sides.
theorem distinct_tickets (ticket index : Nat → Nat) (cut n i j : Nat)
    (decode : ∀ k, k < n → index (ticket k) = k)
    (left : i < cut) (right : cut ≤ j) (valid : j < n) :
    ticket i ≠ ticket j := by
  grind

-- Skipping complete rows before or after flattening a grid agrees.
theorem offset (row col rows cols width : Nat) :
    (row * cols + col) * width + rows * (cols * width) =
    ((rows + row) * cols + col) * width := by
  grind

-- As in Batteries.Data.Char.Basic, the offset crosses the surrogate
-- range. The kernel should not need a stack frame per code point.
abbrev upper := 0x10FFFF
abbrev lower := 0xDFFF

def asChar (n : Nat) (h : n < upper - lower) : Char :=
  Char.ofNatAux (n + (lower + 1)) (.inr (by grind))

end Work
