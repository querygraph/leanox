module
@[noinline] public def twice (n : Nat) := n + n
@[noinline] public def bump (n : Nat) := n + 1
@[noinline] public def exampleCall (n : Nat) := twice (bump n)
public def chooseCall (n : Nat) :=
  if n == 0 then twice 7 else exampleCall n

@[noinline, nospecialize] public def applyOne (f : Nat → Nat) (x : Nat) := f x
@[noinline] public def combine (x y : Nat) := x + y
public def captureCall (n : Nat) := applyOne (combine n) 7

@[extern "leanox_optional_export"] public opaque optionalTarget : Nat → Nat
public def externalCall (n : Nat) := optionalTarget n

-- Words above 2^62 cross compiled calls unboxed and the interpreter's
-- calls boxed; wordCall is compiled, wordInterp is not.
@[noinline] public def mixWord (a b : UInt64) : UInt64 :=
  a * (0x9E3779B97F4A7C15 : UInt64) + (b ^^^ (b >>> 7))
public def wordCall (n : Nat) : Nat :=
  (mixWord (mixWord n.toUInt64 0xF000000000000001) n.toUInt64).toNat
public def wordInterp (n : Nat) : Nat := (mixWord n.toUInt64 0xF000000000000001).toNat
