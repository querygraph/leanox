def grant (request limit : Nat) : Nat :=
  if request ≤ limit then request else limit

theorem bounded (request limit : Nat) :
    Nat.le (grant request limit) limit := by
  unfold grant
  split
  · assumption
  · exact Nat.le_refl limit
