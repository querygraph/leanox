module

public def huge : Nat := 184467440737095516160
public def topScalar : Nat := 9223372036854775807
public def text : String := "hé🙂"
@[expose] public def twice (x : Nat) : Nat := x+x
public theorem checkTwice : twice 4 = 8 := rfl
public unsafe def unsafeId (n : Nat) := n
