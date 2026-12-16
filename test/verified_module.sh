#!/bin/sh
# Rejected changes must leave both files of the last good build usable.
set -eu
tool=$1
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
src=$dir/Rules.lean
out=$dir/rules.ml
cp ../vermod/rejections/Rules.lean "$src"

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
reject 'duplicate bound for first' --int-bound bound --int-bound bound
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
cp ../vermod/rejections/Indexed.lean "$src"
entry=keepTree
reject 'unsupported argument of keepTree' --verified-module keepTree_eq

# Erasing a value parameter would let different Lean types share a codec.
cp ../vermod/rejections/Sized.lean "$src"
entry=keepSized
reject 'expected type parameters for Sized' --verified-module keepSized_eq

# A quantified proposition cannot use the opaque data converter.
cp ../vermod/rejections/Proof.lean "$src"
entry=withProof
reject 'unsupported argument of withProof' --verified-module withProof_eq

# Even a reducible family must not smuggle a loose binder into a codec.
cp ../vermod/rejections/Dependent.lean "$src"
entry=invoke
reject 'unsupported argument of invoke' --verified-module invoke_eq
