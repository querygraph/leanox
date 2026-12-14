namespace Quantified

theorem universal {α : Type u} (p : α → Prop) :
    (∀ x, p x) = (∀ x : α, p x) := rfl

theorem existential {α : Type u} (p : α → Prop) :
    (∃ x, p x) = (∃ x : α, p x) := rfl

theorem grouped {α : Type u} (p : (x y : α) → Prop) :
    (∀ x y, p x y) = (∀ x y : α, p x y) := rfl

theorem dependent (p : Nat → Prop) (q : (i : Nat) → p i → Prop) :
    (∀ i h, q i h) = (∀ (i : Nat) (h : p i), q i h) := rfl

theorem alternating (p : Nat → Nat → Prop) :
    (∀ x, ∃ y, p x y) = (∀ x : Nat, ∃ y : Nat, p x y) := rfl

theorem pair (p : Nat → Nat → Prop) :
    (∃ x y, p x y) = (∃ x y : Nat, p x y) := rfl

theorem bounded (n : Nat) (p : Nat → Prop) :
    (∀ i < n + 1, p i) = (∀ i : Nat, i < n + 1 → p i) := rfl

theorem flipped (n : Nat) (p : Nat → Prop) :
    (∃ i ≥ n, p i) = (∃ i : Nat, n ≤ i ∧ p i) := rfl

theorem anyMember {α : Type u} (xs : List α) (p : α → Prop) :
    (∃ x ∈ xs, p x) = (∃ x : α, x ∈ xs ∧ p x) := rfl

theorem eachMember {α : Type u} (xs : List α) (p : α → Prop) :
    (∀ x ∈ xs, p x) = (∀ x : α, x ∈ xs → p x) := rfl

theorem notMember {α : Type u} (xs : List α) (p : α → Prop) :
    (∀ x ∉ xs, p x) = (∀ x : α, x ∉ xs → p x) := rfl

theorem unequal (x : Nat) :
    (∃ y ≠ x, y = 0) = (∃ y : Nat, y ≠ x ∧ y = 0) := rfl

theorem useIt {α : Type u} (xs : List α) (p : α → Prop)
    (h : ∀ x ∈ xs, p x) (y : α) (hy : y ∈ xs) : p y := h y hy

theorem provide (a : Nat) : ∃ x, x = a := ⟨a, rfl⟩

theorem unnamed (xs : List Nat) :
    (∀ _ ∈ xs, True) = (∀ x : Nat, x ∈ xs → True) := rfl

theorem globalPredicate :
    (∀ n, Nat.succ n = Nat.succ n) = (∀ n : Nat, Nat.succ n = Nat.succ n) := rfl

theorem left (x : Nat) : (∀ y, x = y) = (∀ y : Nat, x = y) := rfl

theorem shadow (x : Bool) (f : Nat → Prop) :
    (∃ x, f x) = (∃ n : Nat, f n) ∧ x = x := ⟨rfl, rfl⟩

end Quantified

namespace FamiliesQ

class Marker (α : Type u) where
  value : α

def pick {α : Type u} [m : Marker α] : α := Marker.value

def select {F : Nat → Type u} [m : ∀ i, Marker (F i)] (i : Nat) : F i :=
  pick

theorem select_correct {F : Nat → Type u} [m : ∀ i, Marker (F i)] (i : Nat) :
    select (F := F) i = @Marker.value (F i) (m i) := rfl

section
variable {F : Nat → Type u} [m : ∀ i, Marker (F i)]
def fromSection (i : Nat) : F i := Marker.value
theorem section_correct (i : Nat) :
    fromSection (F := F) i = @Marker.value (F i) (m i) := rfl
end

def useFamily {F : Nat → Type u} [m : ∀ i, Marker (F i)] : F 0 := select (F := F) 0

instance listMarker {α : Type u} : Marker (List α) where
  value := []

def listChoice : List Nat := select (F := fun _ => List Nat) 1

theorem listTest : listChoice = [] := rfl

end FamiliesQ

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem boundedLookup (xs : List Nat) (i : Nat) :
    ∀ h, List.get xs ⟨i, h⟩ = List.get xs ⟨i, h⟩ := by
  intro h
  rfl

theorem cancelSucc (x y : Nat) (h : Nat.succ x ≤ Nat.succ y) : x ≤ y :=
  Nat.le_of_succ_le_succ h
