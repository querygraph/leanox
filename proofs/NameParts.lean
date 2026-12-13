-- The executable's JSON adapter uses one string or natural per component,
-- ordered from root to leaf. Model the two traversals after JSON parsing.
open Lean
namespace NameParts

inductive Part where
  | text (s : String)
  | index (i : Nat)

def encode : Name → List Part → List Part
  | .anonymous, acc => acc
  | .str p s, acc => encode p (.text s :: acc)
  | .num p i, acc => encode p (.index i :: acc)

def extend (p : Name) : Part → Name
  | .text s => .str p s
  | .index i => .num p i

def decode : List Part → Name → Name
  | [], p => p
  | x :: xs, p => decode xs (extend p x)

theorem decode_prefix (n : Name) :
    ∀ tail : List Part, decode (encode n tail) .anonymous = decode tail n := by
  induction n with
  | anonymous => intro tail; rfl
  | str p s ih => intro tail; exact ih (.text s :: tail)
  | num p i ih => intro tail; exact ih (.index i :: tail)

theorem encode_suffix (xs : List Part) :
    ∀ (p : Name) (tail : List Part), encode (decode xs p) tail = encode p (xs ++ tail) := by
  induction xs with
  | nil => intro p tail; rfl
  | cons x xs ih =>
    intro p tail
    change encode (decode xs (extend p x)) tail = encode p (x :: (xs ++ tail))
    rw [ih (extend p x) tail]
    cases x with
    | text s => rfl
    | index i => rfl

theorem append_empty (xs : List Part) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x :: (xs ++ []) = x :: xs
    rw [ih]

theorem name_roundtrip (n : Name) : decode (encode n []) .anonymous = n :=
  decode_prefix n []

theorem parts_roundtrip (xs : List Part) : encode (decode xs .anonymous) [] = xs := by
  rw [encode_suffix, append_empty]
  rfl

theorem faithful (x y : Name) (h : encode x [] = encode y []) : x = y := by
  have eq := congrArg (fun xs : List Part => decode xs .anonymous) h
  exact Eq.trans (Eq.symm (name_roundtrip x)) (Eq.trans eq (name_roundtrip y))

end NameParts
