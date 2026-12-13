def lengthInput (xs : List Nat) : Nat := xs.length
def revInput (xs : List Nat) : List Nat := xs.reverse
def mapInput (xs : List Nat) : List Nat := xs.map (fun x => x * x + 1)
def sumInput (xs : List Nat) : Nat := xs.sum
def sortInput (xs : List Nat) : List Nat := xs.mergeSort
def powInput (x y : Nat) : Nat := x ^ y
def divInput (x y : Nat) : Nat := x / y
def gcdInput (x y : Nat) : Nat := Nat.gcd x y
def stringInput (s : String) : Nat := s.length
def copyInput (s : String) : String := String.ofByteArray s.toByteArray s.isValidUTF8
def appendInput (x y : String) : String := x ++ y
def helloInput (person : String) : String := "Hello, " ++ person
def phrase : String := "leanox: λ → 🙂"
def productInput (p : Nat × Bool) : Bool × Nat := p.swap

theorem defaultNatSort (xs : List Nat) : sortInput xs = xs.mergeSort Nat.ble := rfl
