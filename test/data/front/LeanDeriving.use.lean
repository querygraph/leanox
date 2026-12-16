import LeanDeriving

open Schedule

def lastChunk : Assignment := { first := 8, count := 2, worker := 3 }

example (a b : Assignment) (h : (a == b) = true) : a.first = b.first := by
  rw [same_assignment a b h]

example (a : Assignment) : (move a 2).toChunk = a.toChunk :=
  move_preserves_chunk a 2

#guard roundTrip lastChunk
#guard lastChunk != move lastChunk 4
#guard compare lastChunk (move lastChunk 4) == .lt
#guard hash lastChunk == hash (move lastChunk 3)
#guard decide (lastChunk = move lastChunk 3)
#synth LawfulBEq Assignment
#synth Ord Assignment
#synth Lean.FromJson Assignment
#synth Lean.ToJson Assignment
#eval Lean.toJson lastChunk
#print axioms same_assignment
