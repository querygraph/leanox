"""Use both implementations to write, import and apply simp registrations."""
from pathlib import Path
import os
import subprocess
import sys
import tempfile

checker = sys.argv[1]
lib = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "lib/lean"
src = Path("../examples/Simplify")


def run(*args, search=None, reject=False):
    env = dict(os.environ, LEAN_PATH=str(search) if search else "")
    p = subprocess.run(args, env=env, capture_output=True, text=True)
    if p.returncode < 0 or bool(p.returncode) != reject:
        raise RuntimeError(f"{args}: {p.returncode}\n{p.stdout}{p.stderr}")
    # With the primary rule erased, Lean rewrites to the fallback and
    # reports the remaining equation instead of "simp made no progress".
    if reject and not any(msg in p.stderr + p.stdout for msg in
                          ("simp", "⊢ 1 + x = x + 1")):
        raise RuntimeError(f"unexpected rejection: {p.stdout}{p.stderr}")


with tempfile.TemporaryDirectory() as directory:
    root = Path(directory)
    generated, reference = root / "out", root / "ref"
    reference.mkdir()
    run("lean", "-R", src, "-o", reference / "Rules.olean", src / "Rules.lean")
    for jobs in [1, 8]:
        run(checker, "build", "--oracle", "-j", str(jobs), "-I", lib, "-o", generated, src / "Main.lean")
        current = {f.name: f.read_bytes() for f in generated.iterdir()}
        if jobs == 1:
            original = current
        elif current != original:
            raise RuntimeError("non-deterministic module output")
    # Keep the source of Rules out of the consumer's tree so that the
    # only way to learn the lemmas is to decode the extension.
    client = root / "Client.lean"
    for provider in [reference, generated]:
        for text, reject in [
            ((src / "Main.lean").read_text(), False),
            ("module\nprelude\nimport Rules\nopen Shift\ntheorem test (x : Nat) : Holds x := by simp [-holds]\n", True),
            ("module\nprelude\nimport Rules\nopen Shift\ntheorem test (x : Nat) : tagged (marker 43) x = x + 1 := by simp\n", True),
            ("module\nprelude\nimport Rules\nopen Shift\ntheorem test (x : Nat) : hidden x = x + 1 := by simp\n", True),
            ("module\nprelude\nimport Rules\nopen Shift\ntheorem test (x : Nat) : shift x = x + 1 := by simp [-shift_eq]\n", True),
        ]:
            client.write_text(text)
            run("lean", "-R", root, client, search=provider, reject=reject)
            run(checker, "native", "-I", provider, "-I", lib, client, reject=reject)
    print("Both kernels and both module producers agree on simp visibility and erasure")
