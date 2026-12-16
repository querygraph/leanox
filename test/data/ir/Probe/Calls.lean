module

/- Parameters occupy consecutive slots. A direct call may permute and
duplicate them, including in tail position. A jump must read the old
values before writing any new ones. -/

@[noinline, nospecialize] private def pick {α : Type} (x y z : α) : Ordering → α
  | .lt => x
  | .eq => y
  | .gt => z

@[noinline] private def choose (x y z : Nat) (order : Ordering) :=
  pick z x y order

@[noinline, nospecialize] private def via (f : Nat → Ordering → Nat) (n : Nat) :=
  f n (compare (n % 3) 1)

private def rotate : Nat → Nat → Nat → Nat → Nat
  | 0, a, b, c => a * 100 + b * 10 + c
  | n+1, a, b, c => rotate n b c a

public def frameCalls (n : Nat) : String :=
  let a := choose n (n+1) n .gt
  let b := choose (n+2) n n .eq
  let c := via (choose (n+3) n) (n+1)
  s!"{a} {b} {c} {rotate n 1 2 3}"

/- Reuse one captured prefix across a long sequence of applications. -/
@[noinline, nospecialize] private def iterate (op : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => iterate op n (op n x)

@[noinline] private def step (a b i x : Nat) := x + i + a + b

public def benchClosure (n : Nat) := iterate (step n 7) n 0

/- One application site sees both new captures and different functions. -/
@[noinline] private def scale (a i x : Nat) := x + a * i

@[noinline, nospecialize] private def rotateLoop (f g h : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => rotateLoop g h f n (f n x)

public def changingClosure (n : Nat) : Nat :=
  rotateLoop (step n 1) (step 2 n) (scale 3) n 0
