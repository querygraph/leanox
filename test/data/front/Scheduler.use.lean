import Lean.Elab
import Scheduler

open Leanox

-- The same inputs as examples/verified_scheduler/demo.ml.
def plan (n g : Nat) := (List.range (chunks n g)).map (bounds n g)

#eval plan 10 4
#eval plan 0 4
example : plan 10 4 = [(0, 4), (4, 8), (8, 10)] := by decide

-- One worker owns each index, including those in a partial last chunk.
example (m g i : Nat) (hg : 0 < g) (hi : i < m + 1) :
    ∃ k, k < chunks (m + 1) g ∧ Writes (m + 1) g k i ∧
      ∀ j, Writes (m + 1) g j i → j = k := by
  obtain ⟨valid, writes⟩ := covered m g i hg hi
  exact ⟨i / g, valid, writes, fun j h => disjoint (m + 1) g j (i / g) i hg h writes⟩

#print axioms covered
#print axioms owner
#print axioms disjoint
