/- A pure model of the backwards reference pass for one owned value.
   Each use either borrows a reference or takes one. Other references
   to the same object are outside this variable's account. -/
namespace Ownership

inductive Use where
  | borrow
  | consume

inductive Op where
  | read
  | take
  | retain
  | release

/- A valid trace leaves exactly zero references. Reads and retains are
   possible only with an existing reference. -/
inductive Valid : Nat → List Op → Prop where
  | done : Valid 0 []
  | read (n : Nat) (xs : List Op) (h : Valid (Nat.succ n) xs) :
      Valid (Nat.succ n) (Op.read :: xs)
  | retain (n : Nat) (xs : List Op) (h : Valid (Nat.succ (Nat.succ n)) xs) :
      Valid (Nat.succ n) (Op.retain :: xs)
  | take (n : Nat) (xs : List Op) (h : Valid n xs) :
      Valid (Nat.succ n) (Op.take :: xs)
  | release (n : Nat) (xs : List Op) (h : Valid n xs) :
      Valid (Nat.succ n) (Op.release :: xs)

def last : Use → List Op
  | .borrow => [Op.read, Op.release]
  | .consume => [Op.take]

def earlier : Use → List Op → List Op
  | .borrow, tail => Op.read :: tail
  | .consume, tail => Op.retain :: Op.take :: tail

def choose (x : Use) : List Use → List Op → List Op
  | [], _ => last x
  | _ :: _, tail => earlier x tail

def plan : List Use → List Op
  | [] => [Op.release]
  | x :: xs => choose x xs (plan xs)

theorem lastValid (x : Use) : Valid 1 (last x) := by
  cases x with
  | borrow => exact Valid.read 0 [Op.release] (Valid.release 0 [] Valid.done)
  | consume => exact Valid.take 0 [] Valid.done

theorem earlierValid (x : Use) (tail : List Op) (h : Valid 1 tail) :
    Valid 1 (earlier x tail) := by
  cases x with
  | borrow => exact Valid.read 0 tail h
  | consume => exact Valid.retain 0 (Op.take :: tail) (Valid.take 1 tail h)

theorem step (x : Use) (xs : List Use) :
    Valid 1 (plan xs) → Valid 1 (plan (x :: xs)) := by
  cases xs with
  | nil => intro h; exact lastValid x
  | cons y ys => intro h; exact earlierValid x (plan (y :: ys)) h

theorem balanced (xs : List Use) : Valid 1 (plan xs) := by
  induction xs with
  | nil => exact Valid.release 0 [] Valid.done
  | cons x tail ih => exact step x tail ih

def useOfBool : Bool → Use
  | .false => .borrow
  | .true => .consume

def number : Op → Nat
  | .read => 0
  | .take => 1
  | .retain => 2
  | .release => 3

def trace (uses : List Bool) : List Nat :=
  (plan (uses.map useOfBool)).map number

end Ownership
