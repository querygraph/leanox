module
@[noinline] public def twice (n : Nat) := n + n
@[noinline] public def bump (n : Nat) := n + 1
@[noinline] public def exampleCall (n : Nat) := twice (bump n)
public def chooseCall (n : Nat) :=
  if n == 0 then twice 7 else exampleCall n

@[noinline, nospecialize] public def applyOne (f : Nat → Nat) (x : Nat) := f x
@[noinline] public def combine (x y : Nat) := x + y
public def captureCall (n : Nat) := applyOne (combine n) 7
