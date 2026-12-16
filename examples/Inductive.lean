inductive Peano
  | zero
  | next (n : Peano)

noncomputable def toNat (p : Peano) : Nat :=
  @Peano.rec.{1} (fun _ => Nat) 0 (fun _ n => n + 1) p

theorem two : toNat (Peano.next (Peano.next Peano.zero)) = 2 := by rfl

inductive Boxed.{u} (A : Type u) : Type u where
  | box (x : A)

noncomputable def unbox (b : Boxed.{0} Nat) : Nat :=
  @Boxed.rec.{1,0} Nat (fun _ => Nat) (fun x => x) b

theorem boxed : unbox (@Boxed.box.{0} Nat 42) = 42 := by rfl

inductive Counted : Nat → Type
  | empty : Counted Nat.zero
  | more (n : Nat) (x : Counted n) : Counted (Nat.succ n)

inductive InfTree where
  | tip
  | branch (children : Nat → InfTree)

mutual
  inductive EvenSteps where
    | zero
    | more (odd : OddSteps)
  inductive OddSteps
    | more (even : EvenSteps)
end

inductive Container (A : Type) where
  | none
  | some (item : A)

inductive Nested where
  | wrap (child : Container Nested)

noncomputable def evenLength (x : EvenSteps) : Nat :=
  @EvenSteps.rec.{1} (fun _ => Nat) (fun _ => Nat)
    0 (fun _ n => n + 1) (fun _ n => n + 1) x

noncomputable def mutualCount : Nat :=
  evenLength (EvenSteps.more (OddSteps.more EvenSteps.zero))

theorem mutualTest : mutualCount = 2 := by rfl

noncomputable def nesting (x : Nested) : Nat :=
  @Nested.rec.{1} (fun _ => Nat) (fun _ => Nat)
    (fun _ n => n + 1) 0 (fun _ n => n) x

noncomputable def nestedCount : Nat :=
  nesting (.wrap (.some (.wrap (.some (.wrap .none)))))

theorem nestedTest : nestedCount = 3 := by rfl

def isZeroStep : EvenSteps → Bool
  | .zero => true
  | .more _ => false

def childPresent : Nested → Bool
  | .wrap .none => false
  | .wrap (.some _) => true

theorem evenCases : isZeroStep (.more (.more .zero)) = false := rfl
theorem nestedCases : childPresent (.wrap (.some (.wrap .none))) = true := rfl

def oddStep (x : EvenSteps) : OddSteps := .more x
def evenStep (x : OddSteps) : EvenSteps := .more x

theorem twoSteps (x : EvenSteps) :
    evenLength (evenStep (oddStep x)) = (evenLength x + 1) + 1 := by rfl
