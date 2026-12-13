"""Local source plus shared binary modules, with and without a resident cache."""
from pathlib import Path
import json
import os
import subprocess
import sys
import tempfile

checker, compare = sys.argv[1:]
lib = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "lib/lean"
example = Path("../examples/Mixed")
with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    default, override, app = (root / name for name in ["default", "override", "app"])
    default.mkdir()
    override.mkdir()
    app.mkdir()
    for path in (example / "App").glob("*.lean"):
        (app / path.name).write_bytes(path.read_bytes())
    entry = app / "Main.lean"
    client = app / "Client.lean"
    args = ["-I", override, "-I", default, "-I", lib]

    def build(module, dest=default, replacement=None):
        text = (example / "Library" / (module + ".lean")).read_text()
        if replacement:
            text = text.replace(*replacement)
        source = dest / (module + ".lean")
        source.write_text(text)
        subprocess.run(["lean", "-R", dest, "-o", source.with_suffix(".olean"), source],
                       env={**os.environ, "LEAN_PATH": str(default)}, check=True)

    build("Shapes")
    build("Alternate")
    env = {**os.environ, "LEAN_PATH": os.pathsep.join([str(default), str(lib)])}
    metadata = root / "extensions"
    with metadata.open("w") as out:
        subprocess.run(["lean", "--run", "../bridge/Extensions.lean", "Alternate"],
                       stdout=out, env=env, check=True)
    subprocess.run([compare, default / "Alternate.olean", metadata], env=env, check=True)

    def run(op, *flags, error=None, names=()):
        r = subprocess.run([checker, op, *args, *flags, entry, *names], capture_output=True, text=True)
        if (error is None and r.returncode) or (error and (not r.returncode or error not in r.stderr)):
            raise RuntimeError(r.stderr)
        return r.stdout

    original = entry.read_text()
    one = run("export", "-j", "1")
    if run("export", "--oracle", "-j", "4") != one:
        raise RuntimeError("different sequential and parallel exports")
    run("native", "--no-axioms", error="disallowed axiom")
    run("compile", "--native", "-o", default / "Shapes.olean", names=("result",),
        error="refusing to overwrite")
    out = root / "program"
    subprocess.run([checker, "compile", "--native", *args, "-o", out, entry, "result"], check=True)
    if subprocess.check_output([out, "5"], text=True).strip() != "8":
        raise RuntimeError("compiled mixed project returned the wrong result")

    reversed_imports = original.replace("import Client\nimport Alternate",
                                        "import Alternate\nimport Client").replace(" 8", " 6")
    entry.write_text(reversed_imports)
    run("native", "--oracle")
    entry.write_text(original)
    original_client = client.read_text()
    client.write_text(original_client + "\ndef leaked := otherBump\n")
    run("native", error="unknown constant otherBump")
    client.write_text(original_client)
    shadow = app / "Shapes.lean"
    shadow.write_text("prelude\ndef identity (x : Prop) := x\n")
    run("native", error="compiled dependency imports local source module Shapes")
    entry.write_text("prelude\nimport Shapes\ndef direct (x : Prop) := identity x\n")
    run("native", "--oracle", "--no-axioms")
    shadow.unlink()
    entry.write_text(original)

    entry.write_text("""import Shapes
def extended (n : Nat) : Nat := Bump.bump (Nat.gcd n 12)
theorem correct : extended 18 = 7 := by rfl
""")
    prelude = ["--prelude", lib / "Init.olean", "--prelude-root"]
    run("native", "--oracle", *prelude, "Nat.gcd")
    run("native", *prelude, "bumpNat", error="unknown prelude declaration bumpNat")
    entry.write_text(original)

    with subprocess.Popen([checker, "serve", *args, entry], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, text=True) as proc:
        def request(value=None, hit=False, error=None):
            print(json.dumps(dict(op="eval", name="result", args=[5])), file=proc.stdin, flush=True)
            r = json.loads(proc.stdout.readline())
            if error:
                if error not in r.get("error", ""):
                    raise RuntimeError(r)
            elif r.get("value") != str(value) or (r["checked"] == 0) != hit:
                raise RuntimeError(r)

        request(8)
        request(8, hit=True)
        entry.write_text(reversed_imports)
        request(6)
        entry.write_text(original)
        request(8)
        # Keep Alternate in the graph, drop Shapes from the client.
        client.write_text(original_client.replace("import Shapes", "import Init.Prelude"))
        # Lean implicitly binds the unknown type name in the header.
        # A record literal cannot be built against that variable.
        request(error="record literal requires a structure, found type variable Sample")
        client.write_text("prelude\nimport Init.Prelude\ndef leaked := Sample.mk\n")
        request(error="unknown constant Sample.mk")
        client.write_text(original_client)
        request(8, hit=True)
        # The entry directly imports only Alternate. Change how its
        # indirect Shapes dependency resolves without touching Alternate.
        entry.write_text("prelude\nimport Alternate\ndef result (n : Nat) := @Bump.bump Nat bumpNat n\n")
        request(6)
        build("Shapes", override, ("bump := Nat.succ", "bump x := x"))
        request(5)
        request(5, hit=True)
        (override / "Shapes.olean").write_bytes(b"corrupt")
        request(error="invalid olean header")
        (override / "Shapes.olean").unlink()
        request(6)
    if proc.returncode:
        raise RuntimeError("server failed")
