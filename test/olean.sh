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

# A shared power can stay unevaluated behind a wrapper. A comparison
# that needs its value must still observe the kernel's size estimate.
lean -R data -o "$tmp/Wrapped.olean" data/Wrapped.lean
"$checker" check -I "$lib" "$tmp/Wrapped.olean" requiresPower
(
  export LEAN_NAT_MAX_SIZE=32768
  "$checker" check -j 8 -I "$lib" "$tmp/Wrapped.olean" wrappedLeft wrappedRight wrappedUnary
  if "$checker" check -I "$lib" "$tmp/Wrapped.olean" requiresPower > "$tmp/refused" 2>&1; then
    exit 1
  fi
  grep -Fq 'requiresPower: the kernel refused to evaluate `Nat.pow`' "$tmp/refused"
)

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

# Check the complete module through the flat store, including its
# compiler-generated partial declaration.
lean -R data -o "$tmp/PartialBlock.olean" data/PartialBlock.lean
"$checker" check -j 4 -I "$lib" "$tmp/PartialBlock.olean"

# Lean distinguishes nested families and counts recursive occurrences
# before reducing the arguments of constructor fields.
lean -R data -o "$tmp/RecursiveSyntax.olean" data/RecursiveSyntax.lean
"$checker" check -j 4 -I "$lib" "$tmp/RecursiveSyntax.olean"

# A recursion on a theorem equals one on a variable, and an application
# to 60,000 arguments costs no more than its length.
lean -R data -o "$tmp/KernelEdges.olean" data/KernelEdges.lean
"$checker" check -j 4 -I "$lib" "$tmp/KernelEdges.olean"

mkdir -p "$tmp/src"

# The emitted implementation exists for execution only. The safe tag
# still reduces via casesOn and the kernel must reject the unsafe root.
cat > "$tmp/src/Tags.lean" <<'EOF'
module
prelude
public import Init.Prelude
public inductive TagChoice (α : Type) where
  | none
  | some (x : α)
EOF
"$checker" build --oracle -R "$tmp/src" -I "$lib" -o "$tmp/out" "$tmp/src/Tags.lean"
"$checker" check -I "$lib" "$tmp/out/Tags.olean" TagChoice.ctorIdx
if "$checker" check -I "$lib" "$tmp/out/Tags.olean" TagChoice.ctorIdx._impl > "$tmp/tag-error" 2>&1; then
  exit 1
fi
grep -F 'unsafe declaration' "$tmp/tag-error"

# The next command must already see the generated size instance, and
# clients must receive it through the binary instance extension.
cat > "$tmp/src/Choices.lean" <<'EOF'
module
prelude
public import Init.SizeOf
public inductive ChoiceSize (α : Type) where
  | empty
  | single (x : α)
  | pair (x y : α)
public theorem emptySize : sizeOf (@ChoiceSize.empty Nat) = 1 := rfl
public theorem pairSize (x y : Nat) :
    sizeOf (ChoiceSize.pair x y) = 1 + sizeOf x + sizeOf y := rfl
EOF
cat > "$tmp/src/Client.lean" <<'EOF'
module
prelude
public import Choices
public theorem singleSize (x : Nat) :
    sizeOf (ChoiceSize.single x) = 1 + sizeOf x := ChoiceSize.single.sizeOf_spec x
EOF
for jobs in 1 8; do
  out="$tmp/choices-$jobs"
  "$checker" build --oracle -j "$jobs" -R "$tmp/src" -I "$lib" -o "$out" "$tmp/src/Choices.lean"
  LEAN_PATH="$out" lean "$tmp/src/Client.lean"
done

# An odd-sized enum exercises unequal halves of the tag table, the
# default leaf beyond the last tag and both equality decisions.
cat > "$tmp/src/Signal.lean" <<'EOF'
module
prelude
public import Init.Data.ToString
public inductive Signal where
  | low
  | mid
  | high
deriving DecidableEq
public theorem lastSignal : Signal.ofNat 20 = Signal.high := rfl
public theorem sameSignal : Signal.mid = Signal.mid := by decide
public theorem distinctSignal : Signal.low ≠ Signal.high := by decide
EOF
"$checker" build --oracle -j 3 -R "$tmp/src" -I "$lib" -o "$tmp/signal" "$tmp/src/Signal.lean"

# inferInstanceAs cannot reuse the decision for a different proposition.
cat > "$tmp/src/WrongDecision.lean" <<'EOF'
module
prelude
public import Init.Prelude
public instance bad : Decidable (1 = 2) := inferInstanceAs (Decidable (Not (1 = 2)))
EOF
if "$checker" build -R "$tmp/src" -I "$lib" -o "$tmp/wrong" "$tmp/src/WrongDecision.lean" > "$tmp/wrong.log" 2>&1; then
  exit 1
fi
grep -F 'bad: type mismatch' "$tmp/wrong.log"

# Priority arithmetic must select the same instance locally and after export.
cat > "$tmp/src/Priorities.lean" <<'EOF'
module
prelude
public import Init.Meta
public class Pick (α : Type) where
  val : α
public instance (priority := high - (mid + 1)) winner : Pick Nat := ⟨7⟩
public instance (priority := 9498) second : Pick Nat := ⟨6⟩
public instance fallback : Pick Nat := ⟨5⟩
public instance (priority := low) : Pick Nat := ⟨4⟩
public instance (priority := 1 - high) last : Pick Nat := ⟨3⟩
public theorem chosen : @Pick.val Nat inferInstance = 7 := rfl
EOF
cat > "$tmp/src/PriorityClient.lean" <<'EOF'
module
prelude
public import Priorities
public theorem chosenAgain : @Pick.val Nat inferInstance = 7 := rfl
EOF
"$checker" build -j 4 --oracle -R "$tmp/src" -I "$lib" -o "$tmp/prio" "$tmp/src/Priorities.lean"
LEAN_PATH="$tmp/prio" lean "$tmp/src/PriorityClient.lean"

# Choose determines the family needed by the earlier quantified dictionary.
cat > "$tmp/src/Delayed.lean" <<'EOF'
module
prelude
public import Init.Meta
public class Choose (α : Type) (β : outParam Type) where
  pick : α → β
public instance : Choose Nat Nat where
  pick n := n
public class Score (α : Type) (i : Nat) where
  score : α → Nat
public def via {α β : Type} [∀ i : Nat, Score β i] [Choose α β] (a : α) : Nat :=
  @Score.score β 0 inferInstance (Choose.pick a)
public def delayed [∀ i : Nat, Score Nat i] (n : Nat) : Nat := via n
EOF
lean "$tmp/src/Delayed.lean"
"$checker" build -j 2 --oracle -R "$tmp/src" -I "$lib" -o "$tmp/delayed" "$tmp/src/Delayed.lean"

# Build the parent hierarchy with Lean and consume its imported metadata.
sh inheritance.sh "$checker" "$tmp" "$lib"

# A name is data even if the corresponding constant has no checked term.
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

# A signed GMP value is legal for Int. Change the sign of 'huge'
# in its Nat field, after the positive tests and before removing
# the private part. Both checkers and the exporter must reject it.
python3 - "$checker" "$lib" "$tmp/Imported.olean" <<'PY'
from pathlib import Path
from struct import pack_into, unpack_from
from subprocess import run
import sys

checker, lib, module = sys.argv[1:]
part = Path(module + '.private')
data = bytearray(part.read_bytes())
# 'huge' is 10 * 2^64 in two limbs after the GMP header.
offset, = (p for p in range(96, len(data)-39, 8)
           if data[p+7] == 250 and unpack_from('<ii8xQQ', data, p+8) == (2, 2, 0, 10))
pack_into('<i', data, offset+12, -2)
part.write_bytes(data)
for mode, roots in [('check', []), ('check', ['huge']), ('export', ['huge'])]:
    result = run([checker, mode, '-I', lib, module, *roots], text=True, capture_output=True)
    assert result.returncode != 0 and 'negative Nat literal' in result.stderr, result
PY

# A private dependency cannot be silently replaced by the public view.
mv "$tmp/Imported.olean.private" "$tmp/missing"
if "$checker" check -I "$lib" "$tmp/Imported.olean" twice; then exit 1; fi

# Trusting dependencies: a false theorem in another library is not looked
# at, and the output says so; one in the library checked is refused.
mkdir -p "$tmp/dep" "$tmp/own/Own"
cp data/Unchecked.lean "$tmp/dep/Dep.lean"
echo 'import Dep' > "$tmp/own/Own/Good.lean"
echo 'theorem own_good : 1 + 1 = 2 := rfl' >> "$tmp/own/Own/Good.lean"
{ echo 'import Own.Good'; cat data/Unchecked.lean; } > "$tmp/own/Own/Bad.lean"
for m in dep/Dep own/Own/Good own/Own/Bad; do
  root=${m%%/*}
  LEAN_PATH="$tmp/dep:$tmp/own" lean -R "$tmp/$root" -o "$tmp/$m.olean" "$tmp/$m.lean"
done
trusting() { LEAN_PATH=${2:-} "$checker" check --trust-dependencies -I "$tmp/dep" -I "$tmp/own" -I "$lib" "$1" > "$tmp/trust" 2>&1; }
trusting "$tmp/own/Own/Good.olean"
grep -q "^TRUSTED, NOT CHECKED: " "$tmp/trust"
grep -q "/dep: Dep (1 modules, 1 declarations)" "$tmp/trust"
grep -q "^1 of [0-9]* declarations checked, 0 errors" "$tmp/trust"
# A module below the library's root brings the whole library with it.
if trusting "$tmp/own/Own/Bad.olean"; then exit 1; fi
grep -q "Own.Bad.false: " "$tmp/trust"
grep -q "^2 of [0-9]* declarations checked, 1 errors" "$tmp/trust"
# Under a search directory that holds both, the two are one library:
# where libraries nest, more is checked and never less.
if trusting "$tmp/own/Own/Good.olean" "$tmp"; then exit 1; fi
grep -q "Dep.false: " "$tmp/trust"
if "$checker" check -I "$tmp/dep" -I "$lib" "$tmp/own/Own/Good.olean" > "$tmp/trust" 2>&1; then exit 1; fi
grep -q "Dep.false: " "$tmp/trust"
if "$checker" check --trust-dependencies "$lib/Init/Prelude.olean" Nat.add; then exit 1; fi

# The store cache: written after a whole check that found none, mapped by
# the next, built again when a source changes or the cache is damaged,
# and the same declarations every way.
cat > "$tmp/src/Cached.lean" <<'EOF2'
prelude
import Init.Prelude
theorem cached_refl (n : Nat) : Eq n n := Eq.refl n
theorem cached_succ : Eq (Nat.succ 1) 2 := Eq.refl 2
EOF2
lean -R "$tmp/src" -o "$tmp/Cached.olean" "$tmp/src/Cached.lean"
cached() { LEANOX_CACHE="$1" LEANOX_STATS=1 "$checker" check -I "$lib" "$tmp/Cached.olean" 2>&1; }
counts=$(cached off | grep "declarations, 0 errors")
expect() {
  out=$(cached "${2:-$tmp/cache}")
  echo "$out" | grep -q "$1" || { echo "$out"; exit 1; }
  test "$(echo "$out" | grep "declarations, 0 errors")" = "$counts"
}
write() { LEANOX_CACHE="$tmp/cache" "$checker" cache -I "$lib" "$tmp/Cached.olean" 2>&1; }
# A check that misses leaves a writer behind, whose last act is to say
# in the log how it went.
settled() {
  tries=0
  until grep -q "cache written" "$tmp/cache/write.log"; do
    tries=$((tries + 1))
    test $tries -lt 600 || { cat "$tmp/cache/write.log"; exit 1; }
    sleep 0.1
  done
}
expect "store cache: No such file"
settled
write | grep -q "cache is current"
chmod 555 "$tmp/cache"
expect "store cache $tmp/cache/"
touch "$tmp/Cached.olean"
expect "store cache: 1 modules decoded again"
chmod 755 "$tmp/cache"
write | grep -q "cache written"
# A file or two that changed are decoded on top of the cache, which
# stays as it is.
touch "$tmp/Cached.olean"
before=$(ls -l "$tmp/cache"/Cached-*.store)
expect "store cache: 1 modules decoded again"
test "$(ls -l "$tmp/cache"/Cached-*.store)" = "$before"
write | grep -q "cache written"
expect "store cache $tmp/cache/"
store=$(ls "$tmp"/cache/Cached-*.store)
python3 -c 'import sys; f = open(sys.argv[1], "r+b"); f.seek(70000); b = f.read(1); f.seek(70000); f.write(bytes([b[0] ^ 1]))' "$store"
expect "store cache: corrupt"
settled
head -c 1000 "$store" > "$tmp/short" && mv "$tmp/short" "$store"
expect "store cache: truncated"
settled

# Exercise both failures even as root. A file in place of the directory
# prevents starting the writer. A directory at the destination prevents
# publishing. Neither failure changes the verdict.
expect "store cache not written" "$tmp/Cached.olean"
mv "$store" "$tmp/saved"
mkdir "$store"
if write > "$tmp/unpublished"; then exit 1; fi
grep -q "not written" "$tmp/unpublished"
test -z "$(find "$tmp/cache" -name '*.tmp' -print)"

# A decode error must remain an error and leave no pending output.
printf 'truncated' > "$tmp/Bad.olean"
if LEANOX_CACHE="$tmp/cache" "$checker" check -I "$lib" "$tmp/Bad.olean"; then exit 1; fi
test -z "$(find "$tmp/cache" -name '*.tmp' -print)"
