"""Exercise a private-body edit below a resident binary prelude."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

checker = sys.argv[1]
prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
lib = Path(prefix) / "lib/lean"
with tempfile.TemporaryDirectory() as directory:
    root = Path(directory)
    binary = root / "Imported.olean"
    prelude = root / "Facade.olean"
    entry = root / "Main.lean"
    entry.write_text("def result : Nat := huge\n")
    (root / "Facade.lean").write_text("import Imported\n")
    source = Path("data/Imported.lean").read_text()
    initial = 184467440737095516160

    def build(module):
        subprocess.run(["lean", "-R", root, "-o", root / (module + ".olean"),
                        root / (module + ".lean")], check=True, env={**os.environ, "LEAN_PATH": directory})

    def update(value):
        (root / "Imported.lean").write_text(source.replace(str(initial), str(value)))
        build("Imported")
        return [p.read_bytes() for p in [binary, root / "Imported.olean.server"]]

    unchanged = update(initial)
    build("Facade")
    args = [checker, "serve", "-I", root, "-I", lib, "--prelude", prelude,
            "--prelude-root", "huge", "--no-axioms", entry]
    with subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as proc:
        def evaluate(value, cached):
            print('{"op":"eval","name":"result"}', file=proc.stdin, flush=True)
            reply = json.loads(proc.stdout.readline())
            if (reply.get("value") != str(value) or
                    reply["checked"] != (0 if cached else reply["declarations"])):
                raise RuntimeError(reply)

        evaluate(initial, False)
        evaluate(initial, True)
        if unchanged != update(initial + 1):
            raise RuntimeError("expected only the private part to change")
        evaluate(initial + 1, False)
        evaluate(initial + 1, True)
    if proc.returncode:
        raise RuntimeError("server failed")
