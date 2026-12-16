import Lean.Elab.Structure
import Lean.Elab.Deriving

namespace Schedule

structure Chunk where
  first : Nat
  count : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Ord, Hashable, Lean.ToJson, Lean.FromJson

structure Assignment extends Chunk where
  worker : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Ord, Hashable, Lean.ToJson, Lean.FromJson

def move (a : Assignment) (worker : Nat) : Assignment := { a with worker }

theorem move_preserves_chunk (a : Assignment) (worker : Nat) :
    (move a worker).toChunk = a.toChunk := by
  rfl

theorem same_assignment (a b : Assignment) (h : (a == b) = true) : a = b :=
  eq_of_beq h

def roundTrip (a : Assignment) : Bool :=
  match Lean.fromJson? (α := Assignment) (Lean.toJson a) with
  | .ok b => a == b
  | .error _ => false

#eval roundTrip { first := 8, count := 2, worker := 3 }

end Schedule
