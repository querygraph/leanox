/- A job is represented by the proposition that its check succeeds.
   A batch succeeds when every job in the list succeeds. The proof uses
   only the native parser, dependent recursors and explicit applications. -/
inductive Jobs where
  | empty
  | push (job : Prop) (tail : Jobs)

inductive Success : Prop where
  | ok

inductive Together (A B : Prop) : Prop where
  | intro (left : A) (right : B)

noncomputable def joinJobs (xs ys : Jobs) : Jobs :=
  @Jobs.rec.{1} (fun _ => Jobs) ys (fun p _ rest => Jobs.push p rest) xs

noncomputable def validJobs (xs : Jobs) : Prop :=
  @Jobs.rec.{1} (fun _ => Prop) Success (fun p _ rest => Together p rest) xs

theorem firstJob (P Q : Prop) (h : Together P Q) : P :=
  @Together.rec.{0} P Q (fun _ => P) (fun p _ => p) h

theorem remainingJobs (P Q : Prop) (h : Together P Q) : Q :=
  @Together.rec.{0} P Q (fun _ => Q) (fun _ q => q) h

theorem joinValid (xs ys : Jobs) :
    validJobs xs → validJobs ys → validJobs (joinJobs xs ys) :=
  @Jobs.rec.{0} (fun zs => validJobs zs → validJobs ys → validJobs (joinJobs zs ys))
    (fun _ hy => hy)
    (fun p zs ih h hy =>
      @Together.intro p (validJobs (joinJobs zs ys))
        (firstJob p (validJobs zs) h)
        (ih (remainingJobs p (validJobs zs) h) hy)) xs

theorem validLeft (xs ys : Jobs) :
    validJobs (joinJobs xs ys) → validJobs xs :=
  @Jobs.rec.{0} (fun zs => validJobs (joinJobs zs ys) → validJobs zs)
    (fun _ => Success.ok)
    (fun p zs ih h =>
      @Together.intro p (validJobs zs)
        (firstJob p (validJobs (joinJobs zs ys)) h)
        (ih (remainingJobs p (validJobs (joinJobs zs ys)) h))) xs

theorem validRight (xs ys : Jobs) :
    validJobs (joinJobs xs ys) → validJobs ys :=
  @Jobs.rec.{0} (fun zs => validJobs (joinJobs zs ys) → validJobs ys)
    (fun h => h)
    (fun p zs ih h =>
      ih (remainingJobs p (validJobs (joinJobs zs ys)) h)) xs

theorem swapBatches (xs ys : Jobs) (h : validJobs (joinJobs xs ys)) :
    validJobs (joinJobs ys xs) :=
  joinValid ys xs (validRight xs ys h) (validLeft xs ys h)
