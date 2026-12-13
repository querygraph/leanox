import Batches

/- Model a terminating deterministic query. The next key to read can
   depend on earlier answers. For example, a name lookup can select
   which declaration's body to inspect. Zero can represent a miss. -/
namespace Incremental

inductive Query where
  | done (result : Nat)
  | read (key : Nat) (next : Nat → Query)

noncomputable def execute (env : Nat → Nat) (q : Query) : Nat :=
  @Query.rec.{1} (fun _ => Nat) (fun n => n)
    (fun key _ results => results (env key)) q

/- Validate just the path visited in the old environment. -/
noncomputable def agrees (old new : Nat → Nat) (q : Query) : Prop :=
  @Query.rec.{1} (fun _ => Prop) (fun _ => Success)
    (fun key _ rest => Together (old key = new key) (rest (old key))) q

theorem readStep (old new : Nat → Nat) (key : Nat) (next : Nat → Query)
    (ih : ∀ x : Nat, agrees old new (next x) →
      execute old (next x) = execute new (next x))
    (h : agrees old new (Query.read key next)) :
    execute old (Query.read key next) = execute new (Query.read key next) := by
  change execute old (next (old key)) = execute new (next (new key))
  rw [← firstJob (old key = new key) (agrees old new (next (old key))) h]
  exact ih (old key) (remainingJobs (old key = new key) (agrees old new (next (old key))) h)

theorem reuseCorrect (old new : Nat → Nat) (q : Query) :
    agrees old new q → execute old q = execute new q :=
  @Query.rec.{0}
    (fun t => agrees old new t → execute old t = execute new t)
    (fun _ _ => rfl)
    (readStep old new) q

end Incremental
