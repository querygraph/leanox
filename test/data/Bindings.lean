namespace Policy

def fee (n : Nat) := n + 1
def check (x : Bool) := !x
def members (xs : List (Nat × String)) := xs
def letters (xs : Array Char) := xs
def answer := 42
def optional (n : Nat) : Option Nat := some n
def applyTwice (f : Nat → Nat) (n : Nat) := f (f n)

def dependent (_f : (n : Nat) → n = n) := 42

end Policy

namespace Other

def fee (n : Nat) := n

end Other
