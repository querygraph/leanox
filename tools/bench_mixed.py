"""Benchmark shared compiled dependencies with 1,000 independent clients."""
from pathlib import Path
import subprocess
import sys
import tempfile

from bench_incremental import benchmark


def generate(root):
    src = root / "source"
    src.mkdir()
    library = Path("examples/Mixed/Library")
    subprocess.run(["lean", "-R", library, "-o", root / "Shapes.olean",
                    library / "Shapes.lean"], check=True)
    imports = ["prelude\n"]
    for i in range(1000):
        name = f"Client{i}"
        (src / f"{name}.lean").write_text(f"""prelude
import Shapes
namespace {name}
def sample (n : Nat) : Sample := {{ weight := n, state := Bump.bump n }}
def readState (n : Nat) := (sample n).state
theorem checkState : Eq (readState {i}) {i+1} := Eq.refl {i+1}
end {name}
""")
        imports.append(f"import {name}\n")
    entry = src / "Main.lean"
    entry.write_text("".join(imports))
    return entry, src / "Client500.lean"


if __name__ == "__main__":
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        main, client = generate(root)
        changed = client.read_text().replace("Eq.refl 501", "Eq.refl (readState 500)")
        for jobs in (1, int(sys.argv[1])):
            benchmark(jobs, main, client, flags=["-I", str(root), "-I", str(prefix / "lib/lean")],
                      updated=changed)
