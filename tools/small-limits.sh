#!/bin/sh
# Build LeanOx in DIR with the limits of its 32-bit numbers far smaller:
# small-limits.sh DIR [LINES_AND_NUMBERS_BITS] [ARRAY_BITS]. No file is near
# the real limits, so the code that refuses to pass them is tried this way:
# such a build may refuse a good file, and must accept no bad one.
# small-limits.sh DIR sets makes the sets of variables small instead: masks
# of 5 variables, and caches of 8 entries that always collide.
# Past these a slower way is taken, not a refusal, so such a build must give
# the usual one's answer on every file, and accept any true declaration under
# more binders than a mask has bits.
set -eu
dir=$1 most=${2:-8} longest=${3:-15}
mkdir -p "$dir"
git archive HEAD | tar xf - -C "$dir"
git diff --binary HEAD -- lib bin | (cd "$dir" && GIT_CEILING_DIRECTORIES=$(dirname "$PWD") git apply --allow-empty)
change() {
  grep -qF "$2" "$dir/$1" || { echo "small-limits.sh: $1 no longer has: $2" >&2; exit 1; }
  sed "s/$2/$3/" "$dir/$1" > "$dir/$1.new" && mv "$dir/$1.new" "$dir/$1"
}
if [ "$most" = sets ]; then
  change lib/store.ml 'let near = 60' 'let near = 5'
  change lib/copies.ml 'let most = 16 and tries = 16' 'let most = 3 and tries = 4'
  change lib/copies.ml 'if reads < 1 lsl 16' 'if reads < 1 lsl 4'
  change lib/frame_cache.ml 'let most = 13 ' 'let most = 2 '
  change lib/frame_cache.ml 'land t.mask)' 'land 7)'
else
  change lib/store.ml 'let most = 1 lsl 30' "let most = 1 lsl $most"
  change lib/ints.ml 'let longest = 0x7FFFFFFF' "let longest = 1 lsl $longest - 1"
  change lib/nbe.ml 'let scopes = 1 lsl 29' "let scopes = 1 lsl $most"
fi
cd "$dir" && dune build --root . --profile release bin/main.exe
