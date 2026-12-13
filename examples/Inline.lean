namespace Inlining

@[inline] def twice {α : Type u} (f : α → α) (x : α) := f (f x)

@[always_inline] def bump (x : Nat) := x + 3

@[noinline] def multiply (x y : Nat) := x * y

@[macro_inline] def choose {α : Type u} (n : Nat) (yes no : α) :=
  if n = 0 then yes else no

@[inline_if_reduce] def classify : Bool → Nat
  | true => 11
  | false => 7

def constantCase (x : Nat) := x + classify true
def dynamicCase (b : Bool) := classify b
def calculate (x : Nat) := multiply (twice bump x) (twice (fun n => n + x) x)
def gated (n : Nat) := choose n (2 ^ n) 37
def nested (n : Nat) := choose n (choose 0 5 6) (choose 1 7 8)
def usePartial (n : Nat) := let f := twice bump; f n

def accumulate (n acc : Nat) : Nat :=
  match n with
  | 0 => acc + 1
  | k + 1 => accumulate k (twice (fun x => x + k) acc)

def doubleDown (n acc : Nat) : Nat :=
  match n with
  | 0 => acc
  | k + 1 => doubleDown k (acc * 2)

def trim (n acc : Nat) : Nat :=
  match n with
  | 0 => acc
  | k + 1 => trim k (Nat.succ acc - k)

def quotient (n acc : Nat) : Nat :=
  match n with
  | 0 => acc
  | k + 1 => quotient k ((acc + 7) / (k % 3) + acc)

def residue (n acc : Nat) : Nat :=
  match n with
  | 0 => acc
  | k + 1 => residue k ((acc * 47 + k) % (k * 7))

theorem divideZero : quotient 1 55 = 55 := rfl
theorem divideOne : quotient 2 55 = 117 := rfl
theorem modZero : residue 1 3 = 141 := rfl

theorem wide : doubleDown 64 1 = 18446744073709551616 := rfl
theorem grows : accumulate 5 4611686018427387900 = 4611686018427387921 := rfl
theorem closed : calculate 4 = 120 := rfl
theorem zero : gated 0 = 1 := rfl
theorem opened (x : Nat) : constantCase x = x + 11 := rfl

def guarded (α : Nat) : Nat := if α = 0 then panic! "α is zero" else α
def impossible (n : Nat) : Nat := if n = 5 then unreachable! else n

theorem fallback : guarded 0 = 0 := rfl
theorem skip : impossible 0 = 0 := rfl

end Inlining
