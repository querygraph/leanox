#!/bin/zsh
# tools/ab-front.sh RUNS SOURCE.lean A B
# Interleave two front-end runners (aot_run.exe or ir_run.exe builds)
# compiling one module of Lean's own source tree on a single domain
# (LEANOX_MAX_DOMAINS=1), and print each build's minimum instructions
# and cycles. At 8 domains the same binary's instruction count varies
# up to 7% between runs; on one domain it repeats to about 0.2%, with an
# occasional mode about 3% higher, hence the minimum. macOS only.
set -eu
runs=$1 src=$2 a=${3:A} b=${4:A}
lib=$(lean --print-libdir)
tmp=$(mktemp -d)
trap 'rm -r -- "$tmp"' EXIT
cd "$(lean --print-prefix)/src/lean"
for r in $(seq $runs); do
  for x in a b; do
    env LEANOX_MAX_DOMAINS=1 LEAN_PATH=$lib /usr/bin/time -l -o $tmp/time ${(P)x} -j 1 -I $lib \
      --fuel 4611686018427387903 --compile $src $tmp/out.olean > $tmp/log 2>&1 \
      || { cat $tmp/log; exit 1; }
    awk '/instructions retired/{i=$1} /cycles elapsed/{c=$1} END{print i, c}' $tmp/time >> $tmp/$x
  done
done
for x in a b; do
  i=$(sort -n $tmp/$x | head -1 | cut -d' ' -f1)
  c=$(sort -k2 -n $tmp/$x | head -1 | cut -d' ' -f2)
  printf "%s  min instructions %.3fG  min cycles %.3fG\n" $x $((i/1e9)) $((c/1e9))
done
