#!/bin/sh
set -eu
checker=$1
lib="$(lean --print-prefix)/lib/lean"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# After any edit, a check through the cache says what one without it
# says. N is how many modules it decodes again.
mkdir -p "$tmp/src/Up" "$tmp/lib/Up" "$tmp/cache"
module() {
  cat > "$tmp/src/Up/$1.lean"
  compile "$1"
}
compile() {
  LEAN_PATH="$tmp/lib:$lib" lean -R "$tmp/src" -o "$tmp/lib/Up/$1.olean" "$tmp/src/Up/$1.lean"
}
top() {
  LEANOX_CACHE="$1" LEANOX_STATS=1 "$checker" check -I "$tmp/early" -I "$tmp/lib" -I "$lib" "$tmp/lib/Up/Top.olean" 2>&1
}
verdict() { grep -E "^[^ ].*: |declarations, " "$1" | grep -v "^writing\|^load" | sort; }
agree() {
  top off > "$tmp/direct" || true
  top "$tmp/cache" > "$tmp/cached" || true
  verdict "$tmp/direct" > "$tmp/a"
  verdict "$tmp/cached" > "$tmp/b"
  test -s "$tmp/a" && cmp "$tmp/a" "$tmp/b" && grep -q "$1" "$tmp/cached" ||
    { echo "$1"; cat "$tmp/direct" "$tmp/cached"; exit 1; }
}
again() { agree "store cache: $1 modules decoded again"; }
module Base <<'EOF2'
def Up.sum : List Nat → Nat | [] => 0 | x :: xs => x + sum xs
theorem Up.base : Up.sum [] = 0 := rfl
EOF2
# Left and Right each hold the equations of Up.sum, made for simp.
module Left <<'EOF2'
import Up.Base
theorem Up.left : Up.sum [1,2] = 3 := by simp [Up.sum]
EOF2
module Right <<'EOF2'
import Up.Base
theorem Up.right : Up.sum [2,2] = 4 := by simp [Up.sum]
EOF2
module Alone <<'EOF2'
import Up.Base
theorem Up.alone (n : Nat) : n + 0 = n := rfl
EOF2
module Top <<'EOF2'
import Up.Left
import Up.Right
import Up.Alone
theorem Up.top : Up.sum [1,2] + 1 = Up.sum [2,2] := by rw [Up.left, Up.right]
EOF2
refresh() {
  LEANOX_CACHE="$tmp/cache" "$checker" cache -I "$tmp/early" -I "$tmp/lib" -I "$lib" "$tmp/lib/Up/Top.olean" 2>&1 |
    grep -q "cache written"
}
refresh
agree "store cache $tmp/cache/"
grep -q " 0 errors" "$tmp/a"
# The top module, one below it, and one that shares declarations with
# another. All that changed since the cache was written counts.
compile Top; again 1
compile Alone; again 2
compile Left; again 4
# An edit that comes to declare what kept modules declare.
refresh
module Alone <<'EOF2'
import Up.Base
theorem Up.alone (n : Nat) : n + 0 = n := rfl
theorem Up.more : Up.sum [5] = 5 := by simp [Up.sum]
EOF2
again 4
# A module no longer imported, and one that is new.
module New <<'EOF2'
import Up.Base
inductive Up.Tree | leaf | node (l r : Up.Tree)
theorem Up.new : Up.sum [] = 0 := Up.base
EOF2
module Top <<'EOF2'
import Up.Left
import Up.New
theorem Up.top : Up.sum [1,2] = 3 := Up.left
EOF2
again 3
# Either of the two that share declarations can go, the other kept.
module Top <<'EOF2'
import Up.Right
theorem Up.top : Up.sum [2,2] = 4 := Up.right
EOF2
again 2
module Top <<'EOF2'
import Up.Left
theorem Up.top : Up.sum [1,2] = 3 := Up.left
EOF2
again 2
module Top <<'EOF2'
import Up.Base
theorem Up.top : Up.sum [] = 0 := Up.base
EOF2
again 1
# A dependency edited under a module that was not rebuilt.
module Top <<'EOF2'
import Up.Left
import Up.Right
import Up.Alone
theorem Up.top : Up.sum [1,2] + 1 = Up.sum [2,2] := by rw [Up.left, Up.right]
EOF2
module Left <<'EOF2'
import Up.Base
theorem Up.other : Up.sum [1,2] = 3 := by simp [Up.sum]
EOF2
agree "Up.top: forward or recursive reference"
# A module now found in an earlier directory, and one not found at all.
module Left <<'EOF2'
import Up.Base
theorem Up.left : Up.sum [1,2] = 3 := by simp [Up.sum]
EOF2
refresh
mkdir -p "$tmp/early/Up"
mv "$tmp/lib/Up/Alone.olean" "$tmp/early/Up/Alone.olean"
again 4
rm "$tmp/early/Up/Alone.olean"
if top "$tmp/cache" > "$tmp/cached"; then exit 1; fi
grep -q "missing module Up.Alone" "$tmp/cached"

# When most of the files changed, the cache is written again.
mkdir -p "$tmp/most/Init"
cp "$lib"/Init/Prelude.olean* "$tmp/most/Init"
prelude() { LEANOX_CACHE="$tmp/cache" LEANOX_STATS=1 "$checker" "$1" "$tmp/most/Init/Prelude.olean" 2>&1; }
prelude cache | grep -q "cache written"
touch "$tmp/most/Init/Prelude.olean"
prelude check > "$tmp/cached"
grep -q "store cache: too much has changed" "$tmp/cached"
tries=0
until grep -q "cache written" "$tmp/cache/write.log"; do
  tries=$((tries + 1))
  test $tries -lt 600 || { cat "$tmp/cache/write.log"; exit 1; }
  sleep 0.1
done
prelude check | grep -q "store cache $tmp/cache/"
