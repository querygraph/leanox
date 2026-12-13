"""Exercise a stateful Lean loop on independent range inputs."""
from pathlib import Path
from statistics import median
from subprocess import run
import sys

from bench_compiled import sample


def main(jobs, baseline=None):
    if jobs < 2:
        sys.exit("choose at least two domains")
    exe = Path("_build/bench/loops")
    exe.parent.mkdir(parents=True, exist_ok=True)
    run(["_build/default/bin/main.exe", "compile", "--native", "--oracle",
         "-j", str(jobs), "-o", exe, "examples/Loops.lean", "Loops.stride"], check=True)
    commands = [exe] if baseline is None else [exe, Path(baseline)]
    sizes = range(120000, 120256)
    # 2, 5, ..., 3*k-1. The loop bound is exclusive.
    inputs = "".join(f'["Loops.stride",{n}]\n' for n in sizes)
    expected = "".join(f"{k*(3*k+1)//2}\n" for n in sizes for k in [n//3])
    workload = inputs.encode(), expected.encode()
    times = {(cmd, j): [] for cmd in commands for j in (1, jobs)}
    for i, j in enumerate([1, jobs, jobs, 1, 1, jobs]):
        for cmd in commands[::1 if i % 2 == 0 else -1]:
            times[cmd, j].append(sample([cmd, "--batch", "-j", str(j)], workload))
    for cmd in commands:
        one, many = (median(times[cmd, j]) for j in (1, jobs))
        print(f"{cmd} {one:.4f} s on 1, {many:.4f} s on {jobs} domains, {one/many:.2f}x")


if __name__ == "__main__":
    main(int(sys.argv[1]), *sys.argv[2:])
