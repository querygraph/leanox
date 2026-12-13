"""Exercise parallelism across modules with narrow declaration layers."""

from pathlib import Path
import sys

from bench_native import measure, workload


def generate(root):
    root.mkdir(exist_ok=True, parents=True)
    (root / "Shared.lean").write_text("namespace Shared\ndef seed := 0\nend Shared\n")
    imports = []
    for i, text in enumerate(workload(1000)):
        module = f"Client{i}"
        body = text.replace(f"| 0 => {i}", f"| 0 => Shared.seed + {i}")
        (root / f"{module}.lean").write_text(f"import Shared\nnamespace {module}\n{body}end {module}\n")
        imports.append(f"import {module}\n")
    path = root / "Main.lean"
    path.write_text("".join(imports))
    return path


if __name__ == "__main__":
    measure(generate(Path("_build/bench/Modules")), int(sys.argv[1]))
