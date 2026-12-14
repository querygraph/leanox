#!/bin/sh
set -eu
checker=$1
compare=$2
prefix=$(lean --print-prefix)
lib="$prefix/lib/lean"
exporter="$prefix/bin/leanexport"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# Every default root in a small library module, including its inductive
# blocks. Read binder lists separately because leanexport shares types.
"$exporter" Init.Prelude > "$tmp/prelude.ndjson"
lean --run ../bridge/Binders.lean Init.Prelude > "$tmp/prelude.binders"
"$compare" "$lib/Init/Prelude.olean" "$tmp/prelude.ndjson" "$tmp/prelude.binders"
"$checker" check --oracle "$lib/Init/Prelude.olean"

# A new three-part module with cross-region references, bignums and
# UTF-8 strings. Check the same roots via both decoders.
lean -R data -o "$tmp/Imported.olean" data/Imported.lean
export LEAN_PATH="$tmp"
"$checker" check -I "$lib" "$tmp/Imported.olean" balancedResidue
set -- huge topScalar text checkTwice
"$exporter" Imported -- "$@" > "$tmp/export.ndjson"
LEAN_PATH="$tmp:$lib" "$compare" "$tmp/Imported.olean" "$tmp/export.ndjson" - "$@"
"$checker" export -I "$lib" --no-axioms -j 1 "$tmp/Imported.olean" "$@" > "$tmp/one"
"$checker" export -I "$lib" --no-axioms --oracle -j 4 "$tmp/Imported.olean" "$@" > "$tmp/four"
cmp "$tmp/one" "$tmp/four"
if "$checker" check -I "$lib" "$tmp/Imported.olean" unsafeId; then exit 1; fi

# A name is data even if the corresponding constant has no checked term.
mkdir -p "$tmp/src"
cat > "$tmp/src/Quoted.lean" <<'EOF'
module
prelude
public import Init.Prelude
public def key := ``lcCast
public theorem key_eq : Eq key `lcCast := Eq.refl key
EOF
"$checker" native --oracle -I "$lib" "$tmp/src/Quoted.lean"
echo 'public def bad : Nat := lcCast 1' >> "$tmp/src/Quoted.lean"
if "$checker" native -I "$lib" "$tmp/src/Quoted.lean"; then exit 1; fi
if "$checker" compile -I "$lib" -o "$tmp/Imported.olean.private" "$tmp/Imported.olean" twice; then exit 1; fi
"$checker" compile -I "$lib" -o "$tmp/math" "$tmp/Imported.olean" twice
test "$("$tmp/math" 21)" = 42
test "$("$checker" eval -I "$lib" "$tmp/Imported.olean" huge)" = 184467440737095516160
test "$("$checker" eval -I "$lib" "$tmp/Imported.olean" topScalar)" = 9223372036854775807
"$checker" native --oracle --no-axioms --prelude "$lib/Init.olean" --prelude-root Nat.gcd ../examples/Binary.lean
test "$("$checker" eval --no-axioms "$lib/Init/Data/Nat/Gcd.olean" Nat.gcd 504 156)" = 12

# A private dependency cannot be silently replaced by the public view.
mv "$tmp/Imported.olean.private" "$tmp/missing"
if "$checker" check -I "$lib" "$tmp/Imported.olean" twice; then exit 1; fi
