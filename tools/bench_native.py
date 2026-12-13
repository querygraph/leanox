"""Time two independent layers of recursive definitions and proofs."""

from pathlib import Path
import statistics
import subprocess
import sys
import time


def workload(count):
    for i in range(count):
        n = 20 + i % 31
        a, b = i, i + 1
        for _ in range(n):
            a, b = b, a + b
        yield f"""def sequence{i} : Nat → Nat
  | 0 => {i}
  | 1 => {i + 1}
  | k + 2 => sequence{i} (k + 1) + sequence{i} k

theorem sample{i} : sequence{i} {n} = {a} := by rfl

"""


def measure(path, jobs):
    if jobs < 2:
        sys.exit("choose at least two domains for comparison")
    times = {1: [], jobs: []}
    checker = "_build/default/bin/main.exe"
    for n in [1, jobs, jobs, 1, 1, jobs]:
        start = time.perf_counter()
        subprocess.run([checker, "native", "--no-axioms", "-j", str(n), path], check=True)
        times[n].append(time.perf_counter() - start)
    serial, parallel = (statistics.median(ts) for ts in times.values())
    print(f"Median wall time over three runs on 1 and {jobs} domains")
    print(f"{serial:.4f} s and {parallel:.4f} s, speedup {serial / parallel:.2f}x")


if __name__ == "__main__":
    path = Path("_build/bench/Sequences.lean")
    path.parent.mkdir(exist_ok=True)
    path.write_text("".join(workload(1000)), encoding="utf-8")
    measure(path, int(sys.argv[1]))
