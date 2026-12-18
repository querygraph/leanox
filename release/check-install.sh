#!/bin/sh
# Run on each native Mac against the assembled, trusted release directory.
# The only external runtime dependency allowed by the package is Homebrew GMP.
set -eu
export PATH=/usr/bin:/bin
cd "${1:?pass the directory containing the alpha archives}"
stem=leanox-0.1.0-alpha.1
arch=$(uname -m)
pkg=$stem-macos-$arch
work=$(mktemp -d "${TMPDIR:-/tmp}/leanox-install.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
mkdir "$work/clean home" "$work/fresh install"
cp "$stem.tar.gz" "$pkg.tar.gz" "$pkg.sha256" "$work/fresh install/"
cd "$work/fresh install"
shasum -a 256 "$stem.tar.gz" "$pkg.tar.gz" > expected
cmp expected "$pkg.sha256"
shasum -a 256 -c "$pkg.sha256"
tar -xzf "$pkg.tar.gz"
tar -xzf "$stem.tar.gz"
cd "$pkg"
for f in LICENSE NOTICE PREVIEW.md VERSION lean-toolchain examples/*.lean test/data/*.ndjson; do
  cmp "$f" "../$stem/$f"
done
codesign --verify --strict ./bin/leanox
test "$(lipo -archs ./bin/leanox)" = "$arch"
env -i HOME="$work/clean home" PATH="$PATH" LEANOX_MAX_DOMAINS=4 /bin/sh -eu <<'CHECK'
L=./bin/leanox
"$L" --version | grep -Fx "leanox $(cat VERSION) (Lean $(sed 's|^leanprover/lean4:v||' lean-toolchain))"
"$L" check --no-axioms -j 4 test/data/demo.ndjson > demo.log 2>&1
grep -F '96 declarations, 0 errors, 0 axioms' demo.log
"$L" native --no-axioms examples/Patterns.lean
test "$("$L" eval --native examples/Native.lean sumSquares 7 24)" = 625
"$L" export -j 4 examples/Patterns.lean > patterns.ndjson
"$L" export -j 1 examples/Patterns.lean > serial.ndjson
cmp serial.ndjson patterns.ndjson
"$L" check --no-axioms patterns.ndjson
rc=0
"$L" check test/data/altered-add.ndjson > reject.log 2>&1 || rc=$?
test "$rc" = 1
grep -F 'primitive dependency Nat.add differs' reject.log
CHECK
echo "$pkg passed isolated installation checks"
