#!/bin/sh
# The checker builds without Lean. Only the IR runtime uses its SAT library.
# Keep the header and archive in lockstep, including the tracing fields.
set -eu
disabled() {
    echo 'let resolve _ = None' > ir_cadical.ml
    : > cadical_stubs.cpp
    : > cadical_solver.ml
    echo '()' > cadical_link.sexp
    exit 0
}

[ "${LEANOX_CADICAL:-auto}" != off ] || disabled
prefix=$(lean --print-prefix 2>/dev/null) || disabled
archive="$prefix/lib/lean/libcadical.a"
[ -f "$archive" ] && [ "$("$prefix/bin/cadical" --version)" = 2.1.2 ] || disabled
cp cadical/solver.ml cadical_solver.ml
cp cadical/ir_cadical.ml ir_cadical.ml
cp cadical/stubs.cpp cadical_stubs.cpp
case $(uname -s) in
    Darwin) printf '("%s" -lc++)\n' "$archive" ;;
    Linux)
        if nm -u "$archive" 2>/dev/null | grep -q '_ZNSt3__1'; then
            printf '("%s" "%s/lib/libc++.a" "%s/lib/libc++abi.a")\n' "$archive" "$prefix" "$prefix"
        else
            printf '("%s" -lstdc++)\n' "$archive"
        fi ;;
    *) disabled ;;
esac > cadical_link.sexp
