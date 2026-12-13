"""Check a single file containing independent structures and derived instances."""
from pathlib import Path
import sys
from bench_derive import digest
from bench_native import measure


def workload(count):
    for i in range(count):
        yield f"""structure Config{i} where
  endPos : Nat := offset + size
  offset : Nat := {i}
  size : Nat := 4
deriving Inhabited, DecidableEq

"""
    for i in range(count):
        yield f"""theorem value{i} : (default : Config{i}).endPos = {i+4} := rfl
theorem different{i} : (default : Config{i}) ≠ {{ offset := {i+1} }} := by decide
"""


if __name__ == "__main__":
    src = Path("_build/bench/Defaults.lean")
    src.parent.mkdir(exist_ok=True)
    src.write_text("".join(workload(256)), encoding="utf-8")
    jobs = int(sys.argv[1])
    if digest(src, 1) != digest(src, jobs):
        sys.exit("serial and parallel default derivation exports differ")
    measure(src, jobs)
