#!/bin/zsh
# tools/ab.sh MODULE_OR_FILE PAIRS A B [JOBS]
# Give an installed module name or a path ending in .olean or .ndjson.
# Interleave two release builds on macOS. Use LEANOX_CACHE=off to
# measure direct decoding. Each warm build needs its own store directory
# because writing the same root with a different build evicts the old one.
set -eu
libdir="$(cd "$(dirname "$0")/.." && lean --print-libdir)"
exec /usr/bin/python3 - "$libdir" "$@" <<'PY'
from pathlib import Path
from statistics import median
from subprocess import run, PIPE, STDOUT
from tempfile import TemporaryDirectory
import os
import re
import sys

if len(sys.argv) not in (6, 7):
    sys.exit("usage: tools/ab.sh MODULE_OR_FILE PAIRS A B [JOBS]")
_, libdir, module, pairs, a, b, *rest = sys.argv
jobs = rest[0] if rest else "1"
if int(pairs) < 1 or int(jobs) < 1:
    sys.exit("PAIRS and JOBS must be positive")
if module.endswith((".olean", ".ndjson")):
    root = Path(module)
else:
    root = Path(libdir) / (module.replace(".", "/") + ".olean")
cache_off = root.suffix == ".ndjson" or os.environ.get("LEANOX_CACHE") == "off"

def measure(exe, directory):
    env = dict(os.environ, LEANOX_CACHE="off" if cache_off else str(directory))
    env.setdefault("LEANOX_LOAD_JOBS", jobs)
    cmd = ["/usr/bin/time", "-l", exe, "check", "-j", jobs, root]
    result = run(cmd, env=env, stdout=PIPE, stderr=STDOUT, text=True)
    output = result.stdout
    if result.returncode or ", 0 errors," not in output or "leanox: store cache" in output:
        sys.exit(output)
    def number(pattern):
        m = re.search(pattern, output)
        if not m:
            sys.exit("missing timing field " + pattern + "\n" + output)
        return float(m[1])
    return (number(r"total ([0-9.]+)s"), number(r"load ([0-9.]+)s"), number(r"kernel ([0-9.]+)s"),
            number(r"(\d+)\s+cycles elapsed") / 1e9,
            number(r"(\d+)\s+instructions retired") / 1e9,
            number(r"(\d+)\s+maximum resident set size") / 1e6)

results = {"A": [], "B": []}
with TemporaryDirectory(prefix="leanox-ab-") as directory:
    builds = [("A", a), ("B", b)]
    for name, exe in builds:
        measure(exe, Path(directory) / name)
    for i in range(int(pairs)):
        for name, exe in (builds if i % 2 == 0 else reversed(builds)):
            results[name].append(measure(exe, Path(directory) / name))

print(module, jobs, "workers,", pairs, "pairs,", "direct" if cache_off else "warm")
print("minimum/median    total s, load s, kernel s, cycles G, instructions G, peak MB")
for name, samples in results.items():
    print(name, *(f"{min(xs):.4f}/{median(xs):.4f}" for xs in zip(*samples)))

# Keep runs from each round together, including rounds that ran B first.
# A best run on one build can coincide with a busy run on the other.
def display(ratio):
    return "n/a" if ratio is None else f"{ratio:.3f}"


for label, column in (("total", 0), ("instructions", 4)):
    ratios = [x[column] / y[column] if min(x[column], y[column]) > 0 else None
              for x, y in zip(results["A"], results["B"])]
    valid = [r for r in ratios if r is not None]
    print(f"{label} A/B by round", *(display(r) for r in ratios),
          "median", display(median(valid) if valid else None))
PY
