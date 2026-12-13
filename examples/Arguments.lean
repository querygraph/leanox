namespace Arguments

def digits (a b c : Nat) := 100 * a + 10 * b + c

def offset (x : Nat) (step : Nat := 2) (last : Nat := x + step) : Nat :=
  digits x step last

def repeatDigit (x : Nat) (y := x) (z := y) := digits x y z

def pair {α : Type} (left right : α) : α × α :=
  Prod.mk (snd := right) (fst := left)

def withMiddle (middle : Nat) := digits (b := middle)

def identity := @id.{1}

theorem aliasHidden : identity 8 = 8 := rfl

theorem partialNames : withMiddle (c := 9) (a := 1) (middle := 2) = 129 := rfl

def run (n : Nat) : List Nat :=
  let middle := digits (b := 4)
  let suffix := offset (last := 9)
  let p := pair (right := 3) (α := Nat) n
  [middle n 7, digits n 7 (b := 4), suffix n, offset n,
    offset (step := 5) n, repeatDigit (y := 3) n, p.fst, p.snd]

def bump (xs : List Nat) : List Nat :=
  List.map (f := fun x => x + 1) (α := Nat) (l := xs)

-- The shared JSON export calls this parameter "tail" in Lean 4.36.
-- Both module readers and the bundled prelude should see the original l.
theorem kept (x : Nat) :
    List.filter (l := [x]) (p := fun _ => true) = [x] := rfl

def fill {α : Type} (x : α) [_inst : Inhabited α] (y : α := default) : α × α :=
  (x, y)

theorem dictionary : fill (_inst := Inhabited.mk 4) 3 = (3, 4) := rfl

def prepend (x : Nat) (xs : List Nat) : List Nat :=
  .cons (tail := xs) (head := x)

def sum (n : Nat) (acc : Nat := 0) : Nat :=
  match n with
  | 0 => acc
  | k + 1 => sum (acc := acc + k + 1) (n := k)

theorem total : sum 5 = 15 := rfl

theorem order (x y z : Nat) : digits x z (b := y) = digits x y z := rfl

theorem skipped (y : Nat) : digits (b := y) = fun x z => digits x y z := rfl

theorem dependent (x step : Nat) :
    offset (step := step) x = offset x step (x + step) := rfl

theorem chained (x : Nat) : repeatDigit x = digits x x x := rfl

theorem override (x y : Nat) : repeatDigit x (y := y) = digits x y y := rfl

theorem explicit (x : Nat) : @offset x = fun step last => offset x step last := rfl

theorem labels (n : Nat) : @id (α := Nat) (a := n) = n := rfl

end Arguments
