module
@[noinline] public def twice (n : Nat) := n + n
@[noinline] public def bump (n : Nat) := n + 1
public def exampleCall (n : Nat) := twice (bump n)
