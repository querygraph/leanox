"""Check a compiled Option fold and measure parallel batches."""
from pathlib import Path
from statistics import median
import subprocess
import sys

from bench_compiled import sample

source = """def positive (n : Nat) : Option Nat := if n = 0 then none else some n

def advance (state : Option Nat) (i : Nat) : Option Nat := do
  let acc ← state
  let n ← positive (i + 1)
  return acc + n

def total (n : Nat) := ((List.range n).foldl advance (some 0)).getD 0

theorem test : total 10 = 55 := rfl
"""


def main(jobs, baseline=None):
    if jobs < 2:
        sys.exit("choose at least two domains")
    root = Path("_build/bench/actions")
    root.mkdir(exist_ok=True, parents=True)
    src = root / "Actions.lean"
    src.write_text(source, encoding="utf-8")
    exe = root / "fold"
    subprocess.run(["_build/default/bin/main.exe", "compile", "--native", "--no-axioms",
                    "-j", str(jobs), "-o", exe, src, "total"], check=True)
    commands = [exe] if baseline is None else [exe, Path(baseline)]
    sizes = range(10000, 10256)
    inputs = "".join(f'["total",{n}]\n' for n in sizes)
    expected = "".join(f"{n*(n+1)//2}\n" for n in sizes)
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
