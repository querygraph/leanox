#!/bin/sh
# Run from the LeanOx root on a trusted, pinned slean checkout.
set -eu
file=${1:-_ref/slean}/tests/lean/compiler/big_nat_literals.lean
checker=${2:-_build/default/bin/main.exe}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
sh tools/prelude.sh Nat.instAndOp Nat.instOrOp Nat.instXorOp Nat.testBit Nat.log2 \
  Nat.nextPowerOfTwo Nat.toUInt64 UInt8.ofNat UInt32.ofNat USize.ofNat Int.instSub \
  Fin.ofNat instCoeTailNatOfNatCast instNatCastInt CoeTail.coe Nat.instNeZeroSucc \
  > "$tmp/prelude.ndjson"
lean "$file" > "$tmp/expected"
test -s "$tmp/expected"
for jobs in 1 4; do
  "$checker" native -j "$jobs" --prelude "$tmp/prelude.ndjson" "$file" > "$tmp/actual"
  diff -u "$tmp/expected" "$tmp/actual"
done
echo "slean big_nat_literals output matches Lean at one and four domains"
