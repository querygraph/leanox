namespace Leanox

-- Every job is a pure check of one declaration against its frozen prefix.
-- Adjacent batches can finish in either order without changing acceptance.
theorem batch_order {α : Type} (check : α → Bool) (a b : List α) :
    (a ++ b).all check = (b ++ a).all check := by
  rw [List.all_append, List.all_append, Bool.and_comm]

theorem partition_sound {α : Type} (check : α → Bool) (chunks : List (List α)) :
    chunks.flatten.all check = chunks.all (fun chunk => chunk.all check) := by
  induction chunks with
  | nil => rfl
  | cons a as ih => rw [List.flatten_cons, List.all_append, ih, List.all_cons]

-- Parallel.init claims chunk k starting at g*k and writes each slot directly.
-- In unbounded arithmetic each live index has one and only one such slot.
theorem unique_slot (i g : Nat) (hg : 0 < g) :
    ∃ p : Nat × Nat, (p.2 < g ∧ g * p.1 + p.2 = i) ∧
      ∀ q : Nat × Nat, q.2 < g → g * q.1 + q.2 = i → q = p := by
  refine ⟨(i / g, i % g), ⟨Nat.mod_lt i hg, Nat.div_add_mod i g⟩, ?_⟩
  intro q hq heq
  apply Prod.ext
  · change q.1 = i / g
    rw [← heq, Nat.mul_add_div hg, Nat.div_eq_of_lt hq, Nat.add_zero]
  · change q.2 = i % g
    rw [← heq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hq]

theorem gather_eq_map {α : Type} (work : Nat → α) (g i : Nat) :
    (fun chunk offset => work (g * chunk + offset)) (i / g) (i % g) = work i :=
  congrArg work (Nat.div_add_mod i g)

-- A worker claims k, writes the half-open interval bounds n g k, and
-- stops when k reaches chunks n g. Both formulas are executable.
def chunks (n g : Nat) : Nat :=
  match n with
  | 0 => 0
  | m + 1 => Nat.succ (m / g)

def bounds (n g k : Nat) : Nat × Nat :=
  let first := g * k
  (first, first + Nat.min g (n - first))

def Writes (n g k i : Nat) : Prop :=
  (bounds n g k).1 ≤ i ∧ i < (bounds n g k).2

theorem empty_range (g : Nat) : chunks 0 g = 0 := rfl

theorem covered (m g i : Nat) (hg : 0 < g) (hi : i < Nat.succ m) :
    i / g < chunks (Nat.succ m) g ∧ Writes (Nat.succ m) g (i / g) i := by
  have q : i / g ≤ m / g := Nat.div_le_div_right (Nat.le_of_lt_succ hi)
  have inside : i % g + g * (i / g) < Nat.succ m := by
    rw [Nat.add_comm, Nat.div_add_mod]
    exact hi
  have rem : i % g < Nat.succ m - g * (i / g) := Nat.lt_sub_of_add_lt inside
  have width : i % g < Nat.min g (Nat.succ m - g * (i / g)) :=
    (@Nat.lt_min (i % g) g (Nat.succ m - g * (i / g))).mpr ⟨Nat.mod_lt i hg, rem⟩
  have endBound := Nat.add_lt_add_left width (g * (i / g))
  refine ⟨Nat.lt_succ_of_le q, Nat.mul_div_le i g, ?_⟩
  exact Eq.mp (congrArg (fun t : Nat => t < (bounds (Nat.succ m) g (i / g)).2)
    (Nat.div_add_mod i g)) endBound

theorem owner (n g k i : Nat) (hg : 0 < g) (h : Writes n g k i) :
    i < n ∧ i / g = k := by
  have lo : g * k ≤ i := h.left
  have hi : i < g * k + Nat.min g (n - g * k) := h.right
  have rem := Nat.sub_lt_left_of_lt_add lo hi
  have short : i - g * k < g := Nat.lt_of_lt_of_le rem (Nat.min_le_left g (n - g * k))
  have fits : i - g * k < n - g * k := Nat.lt_of_lt_of_le rem (Nat.min_le_right g (n - g * k))
  have index : i - g * k + g * k = i := by
    rw [Nat.add_comm, Nat.add_sub_of_le lo]
  constructor
  · exact Eq.mp (congrArg (fun t : Nat => t < n) index) (Nat.add_lt_of_lt_sub fits)
  · rw [← Nat.add_sub_of_le lo, Nat.mul_add_div hg, Nat.div_eq_of_lt short, Nat.add_zero]

theorem disjoint (n g k l i : Nat) (hg : 0 < g)
    (hk : Writes n g k i) (hl : Writes n g l i) : k = l := by
  have leftOwner := owner n g k i hg hk
  have rightOwner := owner n g l i hg hl
  exact Eq.trans (Eq.symm leftOwner.right) rightOwner.right

end Leanox
