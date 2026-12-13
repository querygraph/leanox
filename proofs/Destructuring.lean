namespace Destructuring

theorem nested {p q r : Prop} (h : p ∧ q ∧ r) : r ∧ p := by
  rcases h with ⟨hp, _, hr⟩
  exact ⟨hr, hp⟩

theorem mixed {p q r : Prop} (h : (p ∧ q) ∨ r) : p ∨ r := by
  rcases h with ⟨hp, -⟩ | hr
  · exact Or.inl hp
  · exact Or.inr hr

theorem unpack (p : Nat × Bool) (F : Nat × Bool → Prop) (h : F p) : F p := by
  rcases p with ⟨n, b⟩
  exact h

theorem follow {x y : Nat} (P : Nat → Prop) (h : x = y) (hx : P x) : P y := by
  rcases h with rfl
  exact hx

theorem replaceRight {n x : Nat} (P : Nat → Prop) (h : n + 1 = x) (p : P x) :
    P (n + 1) := by
  rcases h with rfl
  exact p

theorem witness {x : Nat} (P : Nat → Prop) (h : ∃ n : Nat, x = n + 1 ∧ P x) : P x := by
  rcases h with ⟨n, ⟨rfl, h⟩⟩
  exact h

theorem keep {y : Nat} (h : some y = some x) : some y = some x := h

theorem unpackSome (v : Option Nat) (h : v = some x) : v = some x := h

theorem quantified (v : Option Nat) : (∃ x, v = some x) = (∃ x : Nat, v = some x) := rfl

structure PairAt (n : Nat) where
  first : Nat
  link : first + 1 = n

theorem index {n : Nat} (p : PairAt n) (F : Nat → Prop) (h : F n) : F (p.first + 1) := by
  rcases p with ⟨x, rfl⟩
  exact h

theorem revertProof (x y : Nat) (e : x = y)
    (P : (t : Nat) → t = y → Prop) (h : P x e) : P y rfl := by
  rcases e with rfl
  exact h

theorem twoEqualities (x y : Nat) (e : x = 0 ∧ y = 1) (P : Nat → Nat → Prop) (h : P x y) :
    P 0 1 := by
  rcases e with ⟨rfl, rfl⟩
  exact h

theorem deep (x y : Nat) (P : Nat → Prop) (e : x = y) (p : P x)
    (Q : (i : Nat) → P i → Prop) (h : Q x p) : ∃ w : P y, Q y w := by
  rcases e with rfl
  exact ⟨p, h⟩

theorem alternatives (p q : Prop) (h : p ∧ q ∨ q ∧ p) : q := by
  rcases h with ⟨_, h⟩ | ⟨h, _⟩
  · exact h
  · exact h

end Destructuring
