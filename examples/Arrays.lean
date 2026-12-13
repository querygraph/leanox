namespace Arrays

def triple (n : Nat) := #[n, n+1, n+2]
def empty : Array Nat := #[]
def at? (xs : Array Nat) (i : Nat) := xs[i]?
def at! (xs : Array Nat) (i : Nat) := xs[i]!
def atDefault (xs : Array Nat) (i n : Nat) := @Array.get!Internal Nat ⟨n⟩ xs i
def atH (xs : Array Nat) (i : Nat) (h : i < xs.size) := xs[i]'h
def atAuto (xs : Array Nat) (i : Nat) (h : i < xs.size) := xs[i]
def first (n : Nat) := #[n, n + 1, n + 2][0]
def sum (xs : Array Nat) := xs.foldl (fun a b => a + b) 0
def reversed (xs : Array Nat) : List Nat := xs.foldl (fun ys x => x :: ys) []
def small (xs : Array Nat) := xs.filter fun n => n % 2 == 0
def sliced (xs : Array Nat) (i j : Nat) := xs.extract i j
def two (xs : Array Nat) : Nat :=
  match xs with
  | #[x, y] => x + y
  | _ => 0
def swap (xs : Array Nat) := xs.pop ++ xs
def size (xs : Array Nat) := xs.size
def fill (n : Nat) := Array.replicate n 22
def modify (xs : Array Nat) (i x : Nat) := xs.setIfInBounds i x
def nested (xss : Array (Array Nat)) (i j : Nat) : Option Nat := do
  let xs ← xss[i]?
  xs[j]?

def checked (xs : Array Nat) (i : Nat) :=
  if h : i < xs.size then xs[i] else 0

def update (xs : Array Nat) (i x : Nat) :=
  if h : i < xs.size then xs.set i x else xs

def digits (xs : Array Nat) (start stop : Nat) :=
  xs.foldl (fun a b => a * 10 + b) 0 start stop

def backwards (xs : Array Nat) (start stop : Nat) :=
  xs.foldr (fun a b => b * 10 + a) 0 start stop

def window (xs : Array Nat) (start stop : Nat) :=
  xs.filter (fun x => x % 2 == 1) start stop

def grow (xs : Array Nat) : Array Nat :=
  xs.foldl (fun acc x => acc.push (x + 1)) (#[] : Array Nat)

def base := (#[1, 2, 3] : Array Nat).push 4

def fork (n : Nat) :=
  let l := base.push n
  let r := base.push (n + 1)
  (l.toList, (r.pop.push (n+2)).toList, base.toList)

def lookup (xs : Array Nat) (i : Nat) := xs[i]?.getD 99
def lookup2 (xss : Array (Array Nat)) (i j : Nat) := (nested xss i j).getD 99
def labels (xs : Array String) (s : String) := (xs.push s).toList
def fromList (xs : List Nat) := xs.toArray
def fromCtor (xs : List Nat) := Array.mk xs
structure Sample where
  values : Array Nat
  extra : Nat

def pack (x : Nat) := Sample.mk #[x, x+1] (x+2)
def total (s : Sample) := sum s.values + s.extra
theorem packed : total (pack 7) = 24 := rfl

def listFirst (x y : Nat) := [x,y][0]

theorem check : first 42 = 42 := rfl
theorem checkSum : sum #[1,2,3] = 6 := rfl
theorem checkEmpty : lookup #[] 0 = 99 := rfl
theorem singleton {α : Type u} (x : α) : #[x].toList = [x] := rfl
theorem pair {α : Type u} (x y : α) : #[x,y][1] = y := rfl
theorem explicitBound {α : Type u} (xs : Array α) (i : Nat) (h : i < xs.size) :
    xs[i] = xs[i]'h := rfl
theorem matchTwo (x y : Nat) : two #[x,y] = x+y := rfl

-- Indexing delegates to the chosen instance, including its validity predicate.
structure Duo where
  left : Nat
  right : Nat
instance : GetElem Duo Bool Nat (fun _ _ => True) where
  getElem d b _ := if b then d.left else d.right
def choose (x y : Nat) (b : Bool) := (Duo.mk x y)[b]'True.intro
theorem exampleLeft : choose 42 7 true = 42 := rfl

end Arrays
