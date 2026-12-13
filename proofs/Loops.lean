namespace LoopLaws

def run {α β : Type} (f : β → α → β) (xs : List α) (seed : β) : β := Id.run do
  let mut acc := seed
  for x in xs do
    acc := f acc x
  return acc

theorem advance {α β : Type} (f : β → α → β) (x : α) (xs : List α) (seed : β) :
    run f (x :: xs) seed = run f xs (f seed x) :=
  @List.forIn_cons Id α β Id.instMonad (fun a b => ForInStep.yield (f b a)) x xs seed

theorem fold {α β : Type} (f : β → α → β) (xs : List α) :
    ∀ (seed : β), run f xs seed = xs.foldl f seed :=
  @List.rec.{0,0} α (fun ys => ∀ (seed : β), run f ys seed = ys.foldl f seed)
    (fun _ => rfl)
    (fun x ys ih seed => Eq.trans (advance f x ys seed) (ih (f seed x))) xs

def stopAtZero (xs : List Nat) (seed : Nat) : Nat := Id.run do
  let mut total := seed
  for x in xs do
    if x = 0 then break
    total := total + x
  return total

theorem stop (xs : List Nat) (seed : Nat) :
    stopAtZero (0 :: xs) seed = seed := rfl

def skipZero (xs : List Nat) (seed : Nat) : Nat := Id.run do
  let mut total := seed
  for x in xs do
    if x = 0 then continue
    total := total + 1
  return total

theorem skip (xs : List Nat) (seed : Nat) :
    skipZero (0 :: xs) seed = skipZero xs seed :=
  @List.forIn_cons Id Nat Nat Id.instMonad
    (fun x b => if x = 0 then ForInStep.yield b else ForInStep.yield (b + 1)) 0 xs seed

def first (xs : List Nat) (later : Option Nat) : Option Nat := do
  for x in xs do
    return x
  later

theorem early (x : Nat) (xs : List Nat) (later : Option Nat) :
    first (x :: xs) later = some x := rfl

theorem empty (later : Option Nat) : first [] later = later := rfl

end LoopLaws
