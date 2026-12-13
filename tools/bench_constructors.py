"""Time parallel generation and checking of inductive types and their proofs."""

from pathlib import Path
from statistics import median
from subprocess import run
from tempfile import TemporaryDirectory
from time import perf_counter
import argparse


def workload(count, width):
    for i in range(count):
        name = f"Row{i}"
        yield f"inductive {name} where\n"
        for j in range(width):
            yield f"  | c{j} (x : Nat)\n"
        yield f"""
theorem recover{i} (a b : Nat) (h : {name}.c0 a = {name}.c0 b) : a = b := by
  injection h

theorem distinct{i} (a b : Nat) (h : {name}.c0 a = {name}.c{width-1} b) : False := by
  injection h

theorem tag{i} : {name}.ctorIdx ({name}.c{width-1} 0) = {width-1} := rfl

"""


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("jobs", type=int)
    p.add_argument("--families", type=int, default=16)
    p.add_argument("--width", type=int, default=32)
    p.add_argument("--runs", type=int, default=3)
    p.add_argument("--checker", default="_build/default/bin/main.exe")
    p.add_argument("--oracle", action="store_true")
    args = p.parse_args()
    if min(args.jobs, args.width) < 2 or min(args.runs, args.families) < 1:
        p.error("choose at least two workers and constructors and positive family and run counts")
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        source = root / "Cases.lean"
        source.write_text("".join(workload(args.families, args.width)))
        times = {1: [], args.jobs: []}
        for j in times:
            out = root / str(j)
            oracle = ["--oracle"] if args.oracle and j == args.jobs else []
            run([args.checker, "build", "--no-axioms", "-j", str(j), *oracle,
                 "-o", out, source], check=True)
        if (root / "1/Cases.olean").read_bytes() != (root / str(args.jobs) / "Cases.olean").read_bytes():
            raise RuntimeError("module bytes depend on worker count")
        for rep in range(args.runs):
            for j in (times if rep % 2 == 0 else reversed(times)):
                start = perf_counter()
                run([args.checker, "native", "--no-axioms", "-j", str(j), source],
                    capture_output=True, check=True)
                times[j].append(perf_counter() - start)
        serial, parallel = map(median, times.values())
        print(f"{args.families} families × {args.width} constructors, identical modules")
        print(f"1 domain {serial:.4f}s, {args.jobs} domains {parallel:.4f}s, {serial/parallel:.2f}x")


if __name__ == "__main__":
    main()
