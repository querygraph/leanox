namespace Tagged
@[match_pattern] def warm : String := "yellow"
def yellow (color : String) : Bool :=
  match color with
  | warm => true
  | _ => false
theorem color : yellow "yellow" = true := rfl
theorem other : yellow "red" = false := rfl

@[match_pattern] def singleton {α : Type u} (x : α) : List α := [x]
@[match_pattern] abbrev wrapped {α : Type u} (x : α) : Option (List α) := some (singleton x)
def peel {α : Type u} (xs : Option (List α)) : Option α :=
  match xs with
  | wrapped x => some x
  | _ => none
theorem peel_one {α : Type u} (x : α) : peel (some [x]) = some x := rfl
theorem peel_two : peel (some [1,2]) = none := rfl

@[match_pattern] def flip (a b : Nat) : Nat × Nat := (b,a)
def first (v : Nat × Nat) : Nat :=
  match v with
  | flip x _ => x
theorem test : first (7,8) = 8 := rfl

@[match_pattern] def two : Nat := 2
def evenPair : Nat → Bool
  | two => true
  | _ => false
theorem testTwo : evenPair 2 = true := rfl

theorem proofQ {p : Prop} (x : Decidable p) : p ∨ ¬p :=
  match x with
  | Decidable.isTrue h => Or.inl h
  | Decidable.isFalse h => Or.inr h
theorem proofAlias {p : Prop} (x : Decidable p) : p ∨ ¬p :=
  match x with
  | isTrue h => Or.inl h
  | isFalse h => Or.inr h
end Tagged

namespace Tagged
def partialLevels (α : Type u) (β : Type v) : Type (max u v) := Prod.{u} α β
theorem partial_universes (α : Type u) (β : Type v) :
    partialLevels α β = Prod.{u,v} α β := rfl
end Tagged
