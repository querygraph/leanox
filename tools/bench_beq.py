"""Check derivation determinism and measure batches of recursive equality tests."""
from pathlib import Path
from statistics import median
import subprocess
import sys

from bench_compiled import sample
from bench_derive import digest
from bench_native import measure

root = Path("_build/bench/BEq")
source = """inductive Tree (α : Type u) where
  | empty
  | leaf (x : α)
  | branch (l r : Tree α)
deriving BEq, ReflBEq, LawfulBEq
"""
fold = """
def entry (n : Nat) := Tree.branch (.leaf 2) (.branch (.leaf n) .empty)
def hits (n : Nat) :=
  (List.range n).foldl (fun acc i =>
    if entry (i % 3) == entry 1 then acc + 1 else acc) 0

theorem sample : hits 10 = 3 := rfl
"""


def generate(count=256):
    root.mkdir(exist_ok=True, parents=True)
    types = root / "Types.lean"
    types.write_text("".join(f"namespace Family{i}\n{source}end Family{i}\n" for i in range(count)))
    program = root / "Batch.lean"
    program.write_text(source + fold)
    return types, program


def compile_batch(jobs, program, exe):
    subprocess.run(["_build/default/bin/main.exe", "compile", "--native", "--no-axioms",
                    "-j", str(jobs), "-o", exe, program, "hits"], check=True)


def main(jobs, baseline=None):
    if jobs < 2:
        sys.exit("choose at least two domains")
    types, program = generate()
    if digest(types, 1) != digest(types, jobs):
        sys.exit("derivation exports differ")
    measure(types, jobs)
    exe = root / "hits"
    compile_batch(jobs, program, exe)
    commands = [exe] if baseline is None else [exe, Path(baseline)]
    sizes = range(3000, 3256)
    workload = ("".join(f'["hits",{n}]\n' for n in sizes).encode(),
                "".join(f"{(n+1)//3}\n" for n in sizes).encode())
    times = {(cmd, j): [] for cmd in commands for j in (1, jobs)}
    for i, j in enumerate([1, jobs, jobs, 1, 1, jobs]):
        for cmd in commands[::1 if i % 2 == 0 else -1]:
            times[cmd, j].append(sample([cmd, "--batch", "-j", str(j)], workload))
    for cmd in commands:
        one, many = (median(times[cmd, j]) for j in (1, jobs))
        print(f"{cmd} {one:.4f} s on 1, {many:.4f} s on {jobs} domains, {one/many:.2f}x")


if __name__ == "__main__":
    main(int(sys.argv[1]), *sys.argv[2:])
