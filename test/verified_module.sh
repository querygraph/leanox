#!/bin/sh
# Rejected changes must leave both files of the last good build usable.
set -eu
tool=$1
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
src=$dir/Rules.lean
out=$dir/rules.ml
cat > "$src" <<'LEAN'
def first (x y : Nat) := x
theorem bound (x y : Nat) : Nat.le (first x y) x := Nat.le_refl x
theorem partialBound (x : Nat) : Nat.le (first x x) x := Nat.le_refl x
theorem swappedBound (x y : Nat) : Nat.le (first y x) y := Nat.le_refl y
theorem assumedBound (x y : Nat) (h : Nat.le (first x y) y) : Nat.le (first x y) y := h
def choosesFirst (x y : Nat) : Prop := first x y = x
theorem viaPredicate (x y : Nat) : choosesFirst x y := by rfl
theorem unrelated (x : Nat) : x = x := by rfl
theorem proofOnly (x y : Nat) : x = x := Eq.refl (first x y)
axiom assumptionOnly : first 0 0 = 1
theorem intermediate : first 0 0 = 1 := assumptionOnly
theorem untrusted : first 0 0 = 1 := intermediate
LEAN

entry=first
compile() {
  "$tool" compile "$@" -o "$out" "$src" "$entry"
}
# Coverage follows the predicate in the statement, even without a bound.
compile --verified-module viaPredicate
grep -Fx 'val lean_first : Z.t -> Z.t -> Z.t' "${out}i"
compile -j 1 --int-bound bound
grep -Fx 'val lean_first : int -> int -> int' "${out}i"
cp "$out" "$dir/previous"
cp "${out}i" "$dir/interface"
unchanged() {
  cmp "$dir/previous" "$out"
  cmp "$dir/interface" "${out}i"
}
compile -j 8 --int-bound bound
unchanged
reject() {
  expected=$1
  shift
  if compile "$@" 2>"$dir/log"; then
    echo "unexpected success for $*" >&2
    exit 1
  fi
  grep -F "$expected" "$dir/log" || { cat "$dir/log" >&2; exit 1; }
  unchanged
}
reject 'unknown compiled declaration missing' --verified-module missing
reject 'expected a theorem' --verified-module first
reject 'no required theorem mentions first' --verified-module unrelated
reject 'no required theorem mentions first' --verified-module proofOnly
reject 'depends on axiom assumptionOnly' --verified-module untrusted
reject 'expected a universal Nat.le bound' --int-bound partialBound
reject 'expected a universal Nat.le bound' --int-bound swappedBound
reject 'expected a universal Nat.le bound' --int-bound assumedBound
sed 's/:= x$/:= y/' "$src" > "$dir/changed"
mv "$dir/changed" "$src"
reject 'bound' --int-bound bound

# A valid outer type cannot hide an indexed sibling from the boundary.
cat > "$src" <<'LEAN'
mutual
  inductive Root where
    | root (child : Layer 0)
  inductive Layer : Nat → Type where
    | endHere : Layer 0
    | next (tree : Root) : Layer 0
end

def keepTree (r : Root) := r
theorem keepTree_eq (r : Root) : keepTree r = r := by rfl
LEAN
entry=keepTree
reject 'unsupported argument of keepTree' --verified-module keepTree_eq

# Erasing a value parameter would let different Lean types share a codec.
cat > "$src" <<'LEAN'
inductive Sized (n : Nat) where
  | mk (value : Nat)
def keepSized (x : Sized 5) := x
theorem keepSized_eq (x : Sized 5) : keepSized x = x := by rfl
LEAN
entry=keepSized
reject 'expected type parameters for Sized' --verified-module keepSized_eq

# A quantified proposition cannot use the opaque data converter.
cat > "$src" <<'LEAN'
def withProof {p : Prop} (_ : p) (x : Nat) := x
theorem withProof_eq {p : Prop} (h : p) (x : Nat) : withProof h x = x := by rfl
LEAN
entry=withProof
reject 'unsupported argument of withProof' --verified-module withProof_eq

# Even a reducible family must not smuggle a loose binder into a codec.
cat > "$src" <<'LEAN'
def Payload (_ : Bool) : Type := Nat
def invoke (f : (b : Bool) → Payload b) := f true
theorem invoke_eq (f : (b : Bool) → Payload b) : invoke f = f true := by rfl
LEAN
entry=invoke
reject 'unsupported argument of invoke' --verified-module invoke_eq
