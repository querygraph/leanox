-- Leaves may be empty or unequal in size. A fork always joins its
-- left and right results in input order, regardless of completion time.
namespace ArrayChunks

inductive Parts (α : Type u) where
  | leaf (xs : Array α)
  | fork (left right : Parts α)

def collect {α : Type u} {β : Type v} (work : Array α → Array β) : Parts α → Array β
  | .leaf xs => work xs
  | .fork l r => collect work l ++ collect work r

def input {α : Type u} (tree : Parts α) := collect (fun xs => xs) tree

theorem distribute {α : Type u} {β : Type v} (work : Array α → Array β)
    (law : ∀ xs ys : Array α, work (xs ++ ys) = work xs ++ work ys)
    (tree : Parts α) : collect work tree = work (input tree) := by
  induction tree with
  | leaf xs => rfl
  | fork l r left right =>
    change collect work l ++ collect work r = work (input l ++ input r)
    rw [law (input l) (input r), left, right]

theorem map_correct {α : Type u} {β : Type v} (f : α → β) (tree : Parts α) :
    collect (Array.map f) tree = Array.map f (input tree) :=
  distribute (Array.map f) (fun xs ys => @Array.map_append α β f xs ys) tree

theorem filter_correct {α : Type u} (p : α → Bool) (tree : Parts α) :
    collect (fun xs => xs.filter p) tree = (input tree).filter p :=
  distribute (fun xs => xs.filter p)
    (fun xs ys => @Array.filter_append α p xs ys (xs ++ ys).size (@Array.size_append α xs ys)) tree

-- Extract clips the last piece to the array size. The empty leaf is
-- the identity for joining the first zero chunks.
def pieces {α : Type u} (xs : Array α) (g : Nat) : Nat → Parts α
  | 0 => .leaf (xs.extract 0 0)
  | k+1 => .fork (pieces xs g k) (.leaf (xs.extract (g*k) (g*(k+1))))

theorem prefix_eq {α : Type u} (xs : Array α) (g k : Nat) :
    input (pieces xs g k) = xs.extract 0 (g*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change input (pieces xs g k) ++ xs.extract (g*k) (g*(k+1)) = xs.extract 0 (g*(k+1))
    have next : g*k ≤ g*(k+1) := Nat.le_add_right (g*k) g
    rw [ih, @Array.extract_append_extract α xs 0 (g*k) (g*(k+1)),
        @Nat.min_eq_left 0 (g*k) (Nat.zero_le (g*k)), @Nat.max_eq_right (g*k) (g*(k+1)) next]

def count (g : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => m / g + 1

theorem covers (n g : Nat) (hg : 0 < g) : n ≤ g * count g n := by
  cases n with
  | zero => exact Nat.zero_le (g * count g 0)
  | succ m => exact @Nat.lt_mul_div_succ g m hg

theorem input_eq {α : Type u} (xs : Array α) (g : Nat) (hg : 0 < g) :
    input (pieces xs g (count g xs.size)) = xs := by
  rw [prefix_eq]
  apply (@Array.extract_eq_self_iff α 0 (g * count g xs.size) xs).mpr
  exact Or.inr ⟨rfl, covers xs.size g hg⟩

theorem map_chunks {α : Type u} {β : Type v} (f : α → β) (xs : Array α) (g : Nat) (hg : 0 < g) :
    collect (Array.map f) (pieces xs g (count g xs.size)) = xs.map f := by
  rw [map_correct, input_eq xs g hg]

theorem filter_chunks {α : Type u} (p : α → Bool) (xs : Array α) (g : Nat) (hg : 0 < g) :
    collect (fun ys => ys.filter p) (pieces xs g (count g xs.size)) = xs.filter p := by
  rw [filter_correct, input_eq xs g hg]

end ArrayChunks
