"""Time named calls, specialization of dependent defaults and proof checking."""
from pathlib import Path
import sys
from bench_derive import digest
from bench_native import measure


def workload(count):
    for i in range(count):
        step = 1 + i % 19
        n = 15 + i % 31
        total = (n + 1) * step + i
        yield f"""def walk{i} (n : Nat) (step := {step}) (acc : Nat := step + {i}) : Nat :=
  match n with
  | 0 => acc
  | k + 1 => walk{i} (acc := acc + step) (n := k) step

def start{i} := walk{i} (step := {step})

theorem done{i} : start{i} (n := {n}) = {total} := rfl

"""


if __name__ == "__main__":
    src = Path("_build/bench/Arguments.lean")
    src.parent.mkdir(exist_ok=True)
    src.write_text("".join(workload(512)), encoding="utf-8")
    jobs = int(sys.argv[1])
    if digest(src, 1) != digest(src, jobs):
        sys.exit("serial and parallel argument exports differ")
    measure(src, jobs)
