"""Exercise Lean's kernel on the same export with literal dependencies scheduled first."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

checker, = sys.argv[1:]
replay = ["lean", "--run", "../bridge/ReplayExport.lean"]
lib = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "lib/lean"

with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    src = root / "src"
    src.mkdir()
    tagged = src / "Tagged.lean"
    tagged.write_text("module\nprelude\npublic import Init.Core\npublic import Init.Data.List.Notation\n"
                      "@[match_pattern] private def hidden : Nat := 3\n@[expose] public section\n"
                      + Path("../proofs/MatchPatterns.lean").read_text())
    subprocess.run(["lean", "-R", src, "-o", root / "Tagged.olean", tagged], check=True)
    client = root / "Client.lean"
    client.write_text("""prelude
import Tagged
def pickTagged (x : Option (List Nat)) : Nat :=
  match x with
  | Tagged.wrapped n => n
  | _ => 0
theorem pickTagged_ok : pickTagged (some [42]) = 42 := rfl
""")
    export = root / "partial.ndjson"
    with export.open("w") as out:
        subprocess.run([checker, "export", "-j", "4", "-I", root, "-I", lib, client],
                       check=True, stdout=out)
    subprocess.run([*replay, export], check=True)
    subprocess.run([*replay, "data/quotient.ndjson"], check=True)

    # Exchange one color proof for the other, regardless of export order.
    # Both terms are well-formed. Only one has the requested type.
    wrong = root / "wrong.ndjson"
    names = {0: ""}
    proofs = {}
    with export.open() as inp, wrong.open("w") as out:
        for line in inp:
            if '"in":' in line:
                entry = json.loads(line)
                if "str" in entry:
                    part = entry["str"]
                    prefix = names.get(part["pre"])
                    if prefix is not None:
                        names[entry["in"]] = ".".join(filter(None, (prefix, part["str"])))
            if line.startswith('{"thm":'):
                entry = json.loads(line)
                theorem = entry["thm"]
                name = names.get(theorem["name"])
                if name in ("Tagged.color", "Tagged.other"):
                    if proofs:
                        theorem["value"] = next(iter(proofs.values()))
                        line = json.dumps(entry) + "\n"
                    proofs[name] = theorem["value"]
            out.write(line)
    assert set(proofs) == {"Tagged.color", "Tagged.other"}
    rejection = subprocess.run([*replay, wrong], text=True, capture_output=True)
    if rejection.returncode == 0 or "declaration type mismatch, 'Tagged." not in rejection.stderr:
        raise RuntimeError(f"expected a proof type mismatch, got {rejection.stderr}")
