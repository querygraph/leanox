namespace ParallelArrays

def spin : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => spin n ((x * 48271 + 1) % 2147483647)

def transform (xs : Array Nat) (rounds : Nat) :=
  xs.map (fun x => spin rounds x)

def checksum (n rounds : Nat) :=
  (transform (Array.range n) rounds).foldl (fun acc x => acc + x) 0

def stable (n : Nat) :=
  ((Array.range n).filter fun x => x % 3 == 1).reverse

def nested (xs : Array (Array Nat)) :=
  xs.map fun row => row.map fun x => x + 1

def anyZero (xs : Array Nat) (start stop : Nat) :=
  xs.any (fun x => x == 0) start stop

def allZero (xs : Array Nat) (start stop : Nat) :=
  xs.all (fun x => x == 0) start stop

def listLookup (xs : List Nat) (i : Nat) := xs[i]?.getD 0

-- Calls that may print diagnostics must preserve traversal order.
def warn (x : Nat) : Nat :=
  if x = 0 then panic! "start"
  else if x = 4096 then panic! "middle"
  else if x = 8192 then panic! "end"
  else x

def warnings (n : Nat) := (Array.range n).map warn

end ParallelArrays
