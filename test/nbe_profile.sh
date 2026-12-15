#!/bin/sh
# Check the post-session census against the evaluator's allocation counter.
set -eu
profiler=$1
checker=$2
root="$(lean --print-libdir)/Init/Prelude.olean"
serial=$("$profiler" -j 1 "$root" Eq.symm id)
parallel=$("$profiler" -j 2 "$root" id Eq.symm)
test "$serial" = "$parallel"
for decl in id Eq.symm; do
    stats=$(LEANOX_STATS=1 LEANOX_ONLY="$decl" "$checker" check -j 1 "$root" 2>&1)
    expected=$(printf '%s\n' "$stats" | awk '$1 == "values" {print $2}')
    actual=$(printf '%s\n' "$serial" | awk -v name="$decl" '$1 == name {print $2}')
    test -n "$expected" && test "$actual" = "$expected" || {
        echo "$decl expected $expected values, got $actual" >&2
        exit 1
    }
done
printf '%s\n' "$serial" | grep -q ' Eq/3$'
