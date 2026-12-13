/- A model of the ordered output of the parallel writer. Flattening
   two consecutive regions independently and then joining their output
   preserves every element in order, including through empty batches. -/
def joinOutput.{u} (A : Type u) : List A → List A → List A
  | [], ys => ys
  | x :: xs, ys => x :: joinOutput A xs ys

def gatherOutput.{u} (A : Type u) : List (List A) → List A
  | [] => []
  | chunk :: more => joinOutput A chunk (gatherOutput A more)

theorem consCongr.{u} (A : Type u) (x : A) (xs ys : List A) (h : xs = ys) :
    x :: xs = x :: ys :=
  @Eq.rec.{0,u+1} (List A) xs (fun zs _ => x :: xs = x :: zs) rfl ys h

theorem joinAssoc.{u} (A : Type u) (xs ys zs : List A) :
    joinOutput A (joinOutput A xs ys) zs = joinOutput A xs (joinOutput A ys zs) :=
  match xs with
  | [] => rfl
  | x :: tail =>
    consCongr A x (joinOutput A (joinOutput A tail ys) zs)
      (joinOutput A tail (joinOutput A ys zs)) (joinAssoc A tail ys zs)

theorem joinStep.{u} (A : Type u) (chunk tail more combined : List A)
    (h : combined = joinOutput A tail more) :
    joinOutput A chunk combined = joinOutput A (joinOutput A chunk tail) more :=
  by rw [h, joinAssoc A chunk tail more]

theorem gatherJoin.{u} (A : Type u) (xs ys : List (List A)) :
    gatherOutput A (joinOutput (List A) xs ys) =
      joinOutput A (gatherOutput A xs) (gatherOutput A ys) :=
  match xs with
  | [] => rfl
  | chunk :: tail =>
    joinStep A chunk (gatherOutput A tail) (gatherOutput A ys)
      (gatherOutput A (joinOutput (List A) tail ys)) (gatherJoin A tail ys)
