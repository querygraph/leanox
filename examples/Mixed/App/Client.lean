prelude
import Shapes

def makeSample (n : Nat) : Sample := { weight := n, state := Bump.bump n }

instance localBump : Bump Nat where
  bump x := x

def localStep (n : Nat) := Bump.bump (makeSample n).state
