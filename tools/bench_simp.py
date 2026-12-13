"""Check deterministic simp exports and time three independent layers."""
from pathlib import Path
import sys

from bench_derive import digest
from bench_native import measure


def generate(count=1024):
    source = Path("_build/bench/Simp.lean")
    source.parent.mkdir(exist_ok=True, parents=True)
    with source.open("w", encoding="utf-8") as out:
        for i in range(1, count + 1):
            out.write(f"def shift{i} (n : Nat) := {i} + n\n")
        for i in range(1, count + 1):
            out.write(f"@[simp] theorem rule{i} (n : Nat) : shift{i} n = n + {i} := "
                      f"Nat.add_comm {i} n\n")
        for i in range(1, count + 1):
            out.write(f"theorem use{i} (n : Nat) : shift{i} (shift{i} n) = "
                      f"n + {i} + {i} := by simp\n")
    return source


def shared_head(count=1024):
    """Force discrimination below a single head and a nested application."""
    source = Path("_build/bench/SimpShared.lean")
    source.parent.mkdir(exist_ok=True, parents=True)
    with source.open("w", encoding="utf-8") as out:
        out.write("def marker (n : Nat) := n\n")
        out.write("def tagged (tag x : Nat) := tag + x\n")
        for i in range(count):
            out.write(f"@[simp] theorem rule{i} (x : Nat) : tagged (marker {i}) x = "
                      f"x + {i} := Nat.add_comm {i} x\n")
        for i in range(count):
            out.write(f"theorem use{i} (x : Nat) : tagged (marker {i}) x = x + {i} := by simp\n")
    return source


if __name__ == "__main__":
    jobs = int(sys.argv[1])
    if jobs < 2:
        sys.exit("choose at least two domains")
    for path in (generate(), shared_head()):
        print(path.name, flush=True)
        if digest(path, 1) != digest(path, jobs):
            sys.exit("parallel and serial simp exports differ")
        measure(path, jobs)
