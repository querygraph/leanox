"""Measure repeated dependent layers, optionally against a previous checker."""
from pathlib import Path
import statistics
import subprocess
import sys
import time


def workload(width, depth):
    for level in range(depth):
        for lane in range(width):
            arg = "n" if level == 0 else f"wave{level - 1}_{lane} n"
            yield f"def wave{level}_{lane} (n : Nat) : Nat := {arg} + 1\n"


def measure(jobs, previous=None):
    if jobs < 2:
        raise SystemExit("choose at least two domains")
    path = Path("_build/bench/Waves.lean")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("".join(workload(16, 128)))
    checkers = ["_build/default/bin/main.exe"]
    if previous:
        checkers.append(previous)
    times = {(exe, j): [] for exe in checkers for j in (1, jobs)}
    reference = None
    for i, j in enumerate([1, jobs, jobs, 1, 1, jobs, jobs, 1, 1, jobs]):
        for exe in (checkers if i % 2 == 0 else reversed(checkers)):
            flags = ["--no-axioms", "-j", str(j), path]
            start = time.perf_counter()
            subprocess.run([exe, "native", *flags], check=True, stdout=subprocess.DEVNULL)
            times[exe, j].append(time.perf_counter() - start)
            if i < 2:
                out = subprocess.check_output([exe, "export", *flags])
                if reference is None:
                    reference = out
                if not out or out != reference:
                    raise SystemExit(f"export mismatch for {exe} at -j {j}")
    for exe in checkers:
        a, b = (statistics.median(times[exe, j]) for j in (1, jobs))
        print(f"{exe} median wall time, 1 domain {a:.4f}s, {jobs} domains {b:.4f}s, {a/b:.2f}x")


if __name__ == "__main__":
    measure(int(sys.argv[1]), *sys.argv[2:])
