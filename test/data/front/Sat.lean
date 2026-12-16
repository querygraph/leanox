import Std.Sat.CNF.Dimacs
import Std.Tactic.BVDecide
import Lean.Cadical.Basic

-- DIMACS numbers atoms from one, including at and beyond the UInt64 boundary.
#eval show String from
  let c := Std.Sat.CNF.Clause.empty.add (2^64 - 1) false
  Std.Sat.CNF.dimacs ⟨#[c.add (2^100) true]⟩

def forcedBit : IO Bool := do
  let s ← Lean.Cadical.Solver.new
  s.clause (((Std.Sat.CNF.Clause.empty).add 0 false).add 1 true)
  s.assume 0 true
  unless (← s.solve) == .satisfiable do throw <| .userError "unexpected conflict"
  s.val 1

#eval forcedBit

theorem satCongruence (f : BitVec 4 → BitVec 4) (x y : BitVec 4)
    (h : x + 1 = y) : f x = f (y - 1) := by
  bv_decide +uf
