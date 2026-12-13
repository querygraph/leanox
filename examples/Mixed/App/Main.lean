prelude
import Client
import Alternate

def result (n : Nat) := Bump.bump (localStep n)
theorem exampleResult : Eq (result 5) 8 := Eq.refl 8
