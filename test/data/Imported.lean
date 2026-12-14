module

public def huge : Nat := 184467440737095516160
public def topScalar : Nat := 9223372036854775807
public def text : String := "hé🙂"
@[expose] public def twice (x : Nat) : Nat := x+x
public theorem checkTwice : twice 4 = 8 := rfl
public unsafe def unsafeId (n : Nat) := n

-- Keep the argument symbolic. Expanding subtraction on the large
-- modulus before comparing the conditional can exhaust the kernel.
public theorem balancedResidue (n : Nat) :
    Int.bmod (↑(18446744073709551616 - n)) 18446744073709551616 =
      (let m : Nat := 18446744073709551616
       let r := (↑(m - n) : Int) % m
       if r < (m + 1 : Int) / 2 then r else r - m) := rfl
