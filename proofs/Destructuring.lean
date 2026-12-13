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

theorem introAnd (p q : Prop) : p ∧ q → q ∧ p := by
  rintro ⟨hp, hq⟩
  exact ⟨hq, hp⟩

theorem introDep (P : Nat → Prop) : ∀ x y, x = y → P x → P y := by
  rintro x y rfl h
  exact h

theorem both (p q : Prop) : p ∨ q → q ∨ p := by
  rintro (hp | hq)
  · exact Or.inr hp
  · exact Or.inl hq

theorem nestedOr (p q r : Prop) : (p ∨ q) ∧ r → r := by
  rintro ⟨(hp | hq), hr⟩ <;> exact hr

theorem two (p q : Prop) : p ∨ q → p ∨ q → q ∨ p := by
  rintro (hp | hq) (hp' | hq')
  · exact Or.inr hp
  · exact Or.inl hq'
  · exact Or.inr hp'
  · exact Or.inl hq

theorem get (p q : Prop) (h : p ∧ q) : q := by
  obtain ⟨-, hq⟩ := h
  exact hq

theorem triple (p q r : Prop) (h : p ∨ q ∨ r) : r ∨ q ∨ p := by
  obtain hp | hq | hr := h
  · exact Or.inr (Or.inr hp)
  · exact Or.inr (Or.inl hq)
  · exact Or.inl hr

theorem option (P : Option Nat → Prop) (l : P none) (r : ∀ y : Nat, P (some y)) :
    ∀ z, P z := by
  rintro (_ | y)
  · exact l
  · exact r y

theorem getDep {x : Nat} (P : Nat → Prop) (h : ∃ n : Nat, x = n + 1 ∧ P x) : P x := by
  obtain ⟨n, rfl, hx⟩ := h
  exact hx

theorem typed : ∀ a b : Nat, a = b → b = a := by
  rintro (x y : Nat) rfl
  rfl

theorem typedTuple (p q : Prop) : p ∧ q → q := by
  rintro (⟨_, h⟩ : p ∧ q)
  exact h

theorem obtainProof (p q : Prop) (h : p ∧ q) : q := by
  obtain ⟨hp, hq⟩ : p ∧ q
  · exact h
  exact hq

theorem typedObtain (p q : Prop) (h : p ∧ q) : p := by
  obtain ⟨hp, -⟩ : p ∧ q := h
  exact hp

theorem nestedIntro {x : Nat} (P : Nat → Prop) :
    (∃ n : Nat, x = n + 1 ∧ P x) ∨ P x → P x := by
  rintro (⟨n, rfl, h⟩ | h) <;> exact h

theorem omitted (p : Nat → Prop) (h : ∀ n : Nat, p n → p n) (hp : p 1) : p 1 :=
  h _ hp

theorem autoIntro (P : Nat → Prop) : ∀ x : Nat, P x → P x := by
  intros
  assumption

theorem namedIntro (p q : Prop) : p → q → p := by
  intros hp hq
  exact hp

theorem caseOrder (P : Bool → Bool → Prop)
    (ff : P false false) (ft : P false true) (tf : P true false) (tt : P true true)
    (a b : Bool) : P a b := by
  cases a <;> cases b
  · exact ff
  · exact ft
  · exact tf
  · exact tt

end Destructuring
