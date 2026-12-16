import Lean.Elab.Tactic

namespace Work

-- A partial table may contain results for only some of the jobs.
def cached (table : Nat → Option Nat) (run : Nat → Nat) (i : Nat) : Nat :=
  match table i with
  | some v => v
  | none => run i

theorem cached_eq (table : Nat → Option Nat) (run : Nat → Nat)
    (sound : ∀ i v, table i = some v → v = run i) (i : Nat) :
    cached table run i = run i := by
  unfold cached
  split
  · solve_by_elim
  · rfl

-- Populate one entry without changing the result of any job.
theorem remember (run : Nat → Nat) (k i : Nat) :
    cached (fun j => if j = k then some (run k) else none) run i = run i := by
  apply cached_eq
  intro j v hit
  split at hit
  · subst j
    injection hit with h
    exact h.symm
  · contradiction

theorem two_jobs (run : Nat → Nat) (k i j : Nat) :
    let get := cached (fun t => if t = k then some (run k) else none) run
    get i + get j = run i + run j := by
  dsimp only
  conv =>
    lhs
    arg 1
    rw [remember]
  rw [remember]

end Work
