"""Measure checked equality derivation on independent modules."""

from hashlib import sha256
from pathlib import Path
import subprocess
import sys

from bench_native import measure


def generate(root, count=256):
    root.mkdir(exist_ok=True, parents=True)
    names = [f"Family{i}" for i in range(count)]
    for i, name in enumerate(names):
        (root / f"{name}.lean").write_text(f"""namespace {name}
inductive Tree (α : Type) where
  | empty
  | leaf (x : α)
  | node (l r : Tree α)
deriving DecidableEq

def tree (n : Nat) := Tree.node (.leaf {i}) (.node .empty (.leaf n))
theorem same : tree {i} = tree {i} := by decide
theorem different : tree {i} ≠ tree {i + 1} := by decide
theorem disjoint : tree {i} ≠ .empty := by decide
end {name}
""", encoding="utf-8")
    path = root / "Main.lean"
    path.write_text("".join(f"import {name}\n" for name in names))
    return path


def digest(path, jobs):
    command = ["_build/default/bin/main.exe", "export", "--no-axioms", "-j", str(jobs), path]
    return sha256(subprocess.check_output(command)).hexdigest()


if __name__ == "__main__":
    path = generate(Path("_build/bench/Derive"))
    jobs = int(sys.argv[1])
    if digest(path, 1) != digest(path, jobs):
        sys.exit("parallel and serial derivation exports differ")
    measure(path, jobs)
