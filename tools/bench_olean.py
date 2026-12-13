"""Time binary import only. Use leanox check for full kernel verification."""
from pathlib import Path
import statistics
import subprocess
import sys

jobs = int(sys.argv[1])
if jobs < 2:
    sys.exit("choose at least two domains")
module = Path(*sys.argv[2].split(".")).with_suffix(".olean")
prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
path = prefix / "lib" / "lean" / module
exe = "_build/default/tools/bench_olean.exe"
times = {1: [], jobs: []}
counts = set()
for n in [1, jobs, jobs, 1, 1, jobs]:
    count, elapsed = subprocess.check_output([exe, str(n), path], text=True).split()
    counts.add(count)
    times[n].append(float(elapsed))
    print(f"{n} domains, {count} declarations, {elapsed}s", flush=True)
if len(counts) != 1:
    sys.exit("inconsistent declaration count")
serial, parallel = (statistics.median(ts) for ts in times.values())
print(f"Median import {serial:.4f}s and {parallel:.4f}s, speedup {serial/parallel:.2f}x")
