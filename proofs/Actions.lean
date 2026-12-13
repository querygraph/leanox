-- Properties of the terms produced by do elaboration.
namespace ActionLaws

def step {α β : Type u} (action : Option α) (next : α → Option β) : Option β := do
  let x ← action
  next x

theorem bindSome {α β : Type u} (x : α) (next : α → Option β) :
    step (some x) next = next x := rfl

theorem bindNone {α β : Type u} (next : α → Option β) :
    step none next = none := rfl

theorem assoc {α β γ : Type u} (x : Option α) (f : α → Option β) (g : β → Option γ) :
    step (step x f) g = step x (fun a => step (f a) g) := by
  cases x with
  | none => rfl
  | some a => rfl

def ordered (left right : Except Nat Nat) : Except Nat Nat := do
  return (← left) + (← right)

theorem firstError (a b : Nat) :
    ordered (.error a) (.error b) = .error a := rfl

theorem secondError (a b : Nat) :
    ordered (.ok a) (.error b) = .error b := rfl

theorem both (a b : Nat) :
    ordered (.ok a) (.ok b) = .ok (a + b) := rfl

def choose (stop : Bool) (value : Nat) (later : Option Nat) : Option Nat := do
  if stop then return value
  let y ← later
  return value + y

theorem early (n : Nat) (later : Option Nat) :
    choose true n later = some n := rfl

theorem continueSome (n y : Nat) :
    choose false n (some y) = some (n + y) := rfl

theorem continueNone (n : Nat) :
    choose false n none = none := rfl

-- Distinguish an action that failed from a successful action whose
-- result missed the pattern. Only the second case runs the fallback.
def orElseSome {α : Type u} (action : Option (Option α)) (fallback : Option α) : Option α := do
  if let some value ← action then return value
  fallback

theorem orElseSome_eq {α : Type u} (action : Option (Option α)) (fallback : Option α) :
    orElseSome action fallback =
      (match action with
       | none => none
       | some none => fallback
       | some (some value) => some value) := by
  cases action with
  | none => rfl
  | some result =>
    cases result with
    | none => rfl
    | some value => rfl

end ActionLaws
