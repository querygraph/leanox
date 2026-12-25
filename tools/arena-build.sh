#!/bin/sh
# Build the checker with nothing but opam, a C compiler, autoconf, GMP and
# pkg-config: the OxCaml switch goes into this directory, not into the
# user's opam. Used by the Lean Kernel Arena; leaves ./leanox.
# The switch takes most of the time, and is deleted at the end.
set -eu
cd "$(dirname "$0")/.."
jobs=${JOBS:-$(getconf _NPROCESSORS_ONLN)}
export OPAMROOT="$PWD/_opam-root" OPAMYES=1 OPAMJOBS="$jobs" OPAMNODEPEXTS=1 OPAMCOLOR=never
unset OCAMLPATH OCAMLLIB CAML_LD_LIBRARY_PATH OCAMLFIND_DESTDIR OCAMLRUNPARAM 2>/dev/null || true
# The versions of .github/actions/toolchain.
opam init --bare --disable-sandboxing --no-setup
opam switch create 5.4.0+ox \
  --packages=ocaml-variants.5.4.0+ox,oxcaml-compiler.5.4.0-ox9 \
  --repos=ox=git+https://github.com/oxcaml/opam-repository.git#5ff118a6d20fc726ca45ec51f8b2d72428c096dd,default
opam install --switch=5.4.0+ox dune.3.24.2 yojson.2.2.2+ox zarith.1.14+ox1 ocamlfind
opam exec --switch=5.4.0+ox -- dune build --profile release -j "$jobs" bin/main.exe
cp -f _build/default/bin/main.exe leanox
chmod 755 leanox
rm -rf "$OPAMROOT" _build
./leanox check --no-axioms test/data/demo.ndjson
