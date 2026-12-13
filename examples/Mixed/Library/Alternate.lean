prelude
import Shapes
instance otherBump : Bump Nat where
  bump x := Nat.succ (Nat.succ x)
