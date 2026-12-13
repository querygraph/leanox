"""Time dependent instance search and proof checking in one source file."""
from pathlib import Path
import sys

from bench_derive import digest
from bench_native import measure


def workload(count):
    yield Path("examples/Outputs.lean").read_text(encoding="utf-8")
    for i in range(count):
        yield f"""
def score{i} (n : Nat) :=
  Choices.Total.total n + Outputs.Cost.cost [[true, false], [true]]

theorem rated{i} : score{i} {i} = {i + 8} := rfl
"""


if __name__ == "__main__":
    src = Path("_build/bench/Instances.lean")
    src.parent.mkdir(exist_ok=True)
    src.write_text("".join(workload(512)), encoding="utf-8")
    jobs = int(sys.argv[1])
    if digest(src, 1) != digest(src, jobs):
        sys.exit("serial and parallel instance exports differ")
    measure(src, jobs)
