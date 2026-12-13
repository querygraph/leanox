"""Measure checked derivation and compiled formatting on independent inputs."""
from pathlib import Path
from statistics import median
import subprocess
import sys

from bench_compiled import sample
from bench_derive import digest
from bench_native import measure


def main(jobs, baseline=None):
    if jobs < 2:
        sys.exit("choose at least two domains")
    root = Path("_build/bench/Display")
    root.mkdir(exist_ok=True, parents=True)
    types = root / "Types.lean"
    family = """inductive Tree (α : Type u) where
  | empty
  | leaf (x : α)
  | branch (l r : Tree α)
deriving Repr, Hashable
"""
    types.write_text("".join(f"namespace Family{i}\n{family}end Family{i}\n" for i in range(256)))
    if digest(types, 1) != digest(types, jobs):
        sys.exit("parallel and serial exports differ")
    measure(types, jobs)

    exe = root / "display"
    subprocess.run(["_build/default/bin/main.exe", "compile", "--native", "--no-axioms",
                    "-j", str(jobs), "-o", exe, "examples/Display.lean",
                    "Display.showReport", "Display.treeHash"], check=True)
    data = "".join(f'["Display.showReport",{i},{i % 140}]\n["Display.treeHash",{i}]\n'
                   for i in range(4096)).encode()
    expected = subprocess.check_output([exe, "--batch", "-j", "1"], input=data)
    assert len(expected.splitlines()) == 8192
    commands = [exe] if baseline is None else [exe, Path(baseline)]
    times = {(cmd, j): [] for cmd in commands for j in (1, jobs)}
    for i, j in enumerate([1, jobs, jobs, 1, 1, jobs]):
        for cmd in commands[::1 if i % 2 == 0 else -1]:
            times[cmd, j].append(sample([cmd, "--batch", "-j", str(j)], (data, expected)))
    for cmd in commands:
        one, many = (median(times[cmd, j]) for j in (1, jobs))
        print(f"{cmd} {one:.4f} s on 1, {many:.4f} s on {jobs} domains, {one/many:.2f}x")


if __name__ == "__main__":
    main(int(sys.argv[1]), *sys.argv[2:])
