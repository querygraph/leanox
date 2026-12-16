import Lean

@[noinline] def nextWorker (workers current : Nat) : Nat :=
  if current + 1 < workers then current + 1 else 0

theorem nextWorker_lt (workers current : Nat) (h : 0 < workers) :
    nextWorker workers current < workers := by
  unfold nextWorker
  split <;> assumption

#eval (List.range 4).map (nextWorker 4)
