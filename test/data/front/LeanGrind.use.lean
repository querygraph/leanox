import LeanGrind

open Work

example (job : Nat → Nat) (cut n i : Nat) (hi : i < n) :
    (if i < cut then job i else job (cut + (i - cut))) = job i :=
  lookup_split job job (fun k => job (cut + k)) cut n
    (fun _ _ => rfl) (fun _ _ => rfl) i hi

example (ticket index : Nat → Nat) (h : ∀ k, k < 8 → index (ticket k) = k) :
    ticket 3 ≠ ticket 4 :=
  distinct_tickets ticket index 4 8 3 4 h (by decide) (by decide) (by decide)

example (r c : Nat) :
    (r * 8 + c) * 4 + 2 * (8 * 4) = ((2 + r) * 8 + c) * 4 := by
  rw [offset]

#print axioms lookup_split
#print axioms distinct_tickets
#print axioms offset
