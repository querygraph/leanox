"""Compare deterministic fresh builds, including checking the serialized output."""
from pathlib import Path
import re
import statistics
import subprocess
import sys
import tempfile
import time

from bench_modules import generate
from bench_native import workload


def measure(entry, jobs, tmp, entries=()):
    flags = [flag for name in entries for flag in ["--ir", name]]
    checker = "_build/default/bin/main.exe"
    samples = {1: [], jobs: []}
    first = None
    for i, n in enumerate([1, jobs, jobs, 1, 1, jobs]):
        out = tmp / entry.stem / str(i)
        start = time.perf_counter()
        p = subprocess.run([checker, "build", "--no-axioms", "-j", str(n), *flags, "-o", out, entry],
                           stderr=subprocess.PIPE, text=True)
        wall = time.perf_counter() - start
        if p.returncode:
            raise SystemExit(p.stderr)
        writer = float(re.search(r"wrote \d+ modules? in ([0-9.]+)s", p.stderr)[1])
        samples[n].append((wall, writer))
        files = {f.relative_to(out): f.read_bytes() for f in out.rglob("*.olean")}
        if first is None:
            first = files
        if not files or first != files:
            raise SystemExit("inconsistent binary output")
    print(entry.stem, len(first), "files,", sum(map(len, first.values())), "bytes")
    for n, times in samples.items():
        print(n, "domains, medians (wall, writer)", *[round(statistics.median(t), 4) for t in zip(*times)])


if __name__ == "__main__":
    jobs = int(sys.argv[1])
    if jobs < 2:
        sys.exit("choose at least two domains")
    emit_ir = "--ir" in sys.argv[2:]
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        entry = root / "Sequences.lean"
        entry.write_text("".join(workload(1000)))
        measure(entry, jobs, root, [f"sequence{i}" for i in range(1000)] if emit_ir else [])
        measure(generate(root / "Modules"), jobs, root,
                [f"Client{i}.sequence{i}" for i in range(1000)] if emit_ir else [])
