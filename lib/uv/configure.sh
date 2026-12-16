#!/bin/sh
# Use Lean's own libuv for the platform and container accounting rules.
# No toolchain is required to build a standalone proof checker.
set -eu
prefix=$(lean --print-prefix 2>/dev/null || true)
archive=$prefix/lib/libuv.a
if [ -n "$prefix" ] && [ -f "$archive" ] && [ "${LEANOX_UV:-auto}" != off ] &&
   nm -g "$archive" 2>/dev/null | grep -q ' T _\{0,1\}uv_get_available_memory$'; then
    cp uv/hardware.ml ir_hardware.ml
    cp uv/stubs.c hardware_stubs.c
    printf '("%s")\n' "$archive" > uv_link.sexp
else
    echo 'let resolve ~query:_ ~string_arg:_ _ = None' > ir_hardware.ml
    : > hardware_stubs.c
    echo '()' > uv_link.sexp
fi
