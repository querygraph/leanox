"""Compare serial and partitioned builds, then exercise every entry."""

from pathlib import Path
import statistics
import subprocess
import sys
from time import perf_counter

from bench_native import workload


def main():
    jobs = int(sys.argv[1])
    if jobs < 2:
        sys.exit("set JOBS to at least two")
    directory = Path("_build/bench")
    directory.mkdir(parents=True, exist_ok=True)
    source = directory / "Sequences.lean"
    source.write_text("".join(workload(1000)), encoding="utf-8")
    roots = [f"sequence{i}" for i in range(128)]
    queries = []
    expected = []
    for i, name in enumerate(roots):
        a, b = i, i + 1
        for n in range(64):
            queries.append(f'["{name}",{n}]\n')
            expected.append(f"{a}\n")
            a, b = b, a + b
    inputs = "".join(queries).encode()
    expected = "".join(expected).encode()
    elapsed = {1: [], jobs: []}
    for n in [1, jobs, jobs, 1, 1, jobs]:
        binary = directory / f"sequences-{n}"
        start = perf_counter()
        subprocess.run(["_build/default/bin/main.exe", "compile", "--native", "-j",
                        str(n), "--no-axioms", "-o", binary, source, *roots], check=True)
        elapsed[n].append(perf_counter() - start)
        result = subprocess.check_output([binary, "--batch", "-j", str(n)], input=inputs)
        if result != expected:
            sys.exit(f"incorrect result on {n} domains")
    serial, parallel = (statistics.median(values) for values in elapsed.values())
    print(f"128 entries, {len(queries)} correct calls per build")
    print(f"Median build {serial:.4f} s at 1, {parallel:.4f} s at {jobs}, {serial/parallel:.2f}x")


if __name__ == "__main__":
    main()
