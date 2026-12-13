namespace Display

inductive Tree (α : Type u) where
  | empty
  | leaf (x : α)
  | branch (left right : Tree α)
deriving Repr, Hashable

structure Report (α : Type u) where
  αβ : α
  active : Bool
deriving Repr, Hashable

def sample (n : Nat) := Tree.branch (.leaf n) (.branch .empty (.leaf (n + 1)))
def treeHash (n : Nat) := (hash (sample n)).toNat
def rebuild (s : String) : String :=
  match s with
  | .ofByteArray b p => String.ofByteArray b p

theorem rebuild_eq (s : String) : rebuild s = s := by
  cases s with
  | ofByteArray b p => rfl

def labelHash (s : String) := (hash (Report.mk s true)).toNat
def sequenceHash (xs : List Nat) := (hash xs).toNat
def mix (x y : Nat) := (mixHash (UInt64.ofNat x) (UInt64.ofNat y)).toNat
def render (n : Nat) := repr (Report.mk (sample n) false)
def direct (n : Nat) := reprPrec (sample n) 1024

def showReport (n width : Nat) := (render n).pretty width
def showDirect (n width : Nat) := (direct n).pretty width
def showTree (n : Nat) := reprStr (sample n)

open Std.Format in
def lines (s : String) (width indent column : Nat) :=
  let left := append (text "αβ") (append line (text s))
  let right := nest (Int.ofNat 3) (append (align true) (append (text "x") (append line (text "y"))))
  let doc := fill (append left (append line (group right)))
  doc.pretty width indent column

end Display
