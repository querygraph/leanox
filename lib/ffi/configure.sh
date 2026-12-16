#!/bin/sh
# A standalone checker has no host Lean toolchain to describe.
set -eu
unset LEAN_PATH LEAN_SRC_PATH
version=$(sed 's/.*:v//' ../lean-toolchain)
case $(lean --version 2>/dev/null || true) in
    "Lean (version $version,"*) exec lean --run ffi/Flags.lean ;;
    *) printf '%s\n' 'let target = None' 'let values = None' ;;
esac
