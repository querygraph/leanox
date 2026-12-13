"""Compare control flow and effects in standard Lean and compiled OxCaml."""
import json
from pathlib import Path
from subprocess import check_output, run
import sys
import tempfile

reference = r"""
open Lean Loops

def emit [ToJson α] [ToJson β] (name : String) (x : α) (y : β) : IO Unit :=
  IO.println (Json.arr #[Json.arr #[Json.str ("Loops." ++ name), toJson x], toJson y]).compress

def main : IO Unit := do
  let many := (List.range 10000).map (fun x => x % 19)
  for xs in [[], [0], [1], [0,7,2], [7], [3,4,3], [1,2,0,3,4,5,7], [2^100,7,0], many] do
    emit "sum" xs (Loops.sum xs)
    emit "firstFive" xs (firstFive xs.toArray)
    emit "findZero" xs (findZero xs)
    emit "adjust" xs (adjust xs)
    emit "choose" xs (Loops.choose xs)
  for n in List.range 50 ++ [1000, 100000] do
    emit "stride" n (stride n)
    emit "nested" n (nested n)
    emit "pairs" n (pairs n)
    emit "custom" n (custom n)
    emit "inferred" n (inferred n)
"""

checker = sys.argv[1]
example = Path("../examples/Loops.lean")
with tempfile.TemporaryDirectory() as root:
    base = Path(root)
    for name, flags in [("loops", []), ("ranges", ["--ranges"])]:
        files = ["prelude", "loops"] + (["ranges"] if flags else [])
        for ext in ("ndjson", "binders"):
            expected = b"".join(Path(f"../lib/{f}.{ext}").read_bytes() for f in files)
            if ext == "ndjson":
                actual = check_output(["sh", "../tools/loops.sh", *flags])
                (base / "snapshot.ndjson").write_bytes(actual)
            else:
                actual = check_output(["lean", "--run", "../bridge/Binders.lean", "Init",
                                       base / "snapshot.ndjson"])
            assert actual == expected, (name, ext)
    proof = base / "proof.ndjson"
    proof.write_bytes(check_output(["sh", "../tools/loops.sh", "List.forIn_cons"]))
    run([checker, "native", "--oracle", "--prelude", proof, "../proofs/Loops.lean"], check=True)
    source = base / "Compare.lean"
    source.write_text("import Lean\n" + example.read_text() + reference)
    cases = [json.loads(line) for line in check_output(["lean", "--run", source]).splitlines()]
    for case in cases:
        if case[0][0] in ("Loops.firstFive", "Loops.findZero", "Loops.adjust"):
            x = case[1]
            case[1] = ({"ctor": "Option.none", "fields": []} if x is None
                       else {"ctor": "Option.some", "fields": [x]})
    names = sorted({call[0] for call, _ in cases})
    assert len(names) == 10 and len(cases) == 305
    binary = base / "loops"
    args = [checker, "compile", "--native", "-j", "8"]
    run([*args, "--oracle", "-o", binary, example, *names], check=True)
    ml = base / "loops.ml"
    run([*args, "--emit-ml", "-o", ml, example, *names], check=True)
    assert ml.read_text().count("invalid iteration step") == 10
    data = "".join(json.dumps(req) + "\n" for req, _ in cases)
    for jobs in (1, 8):
        out = check_output([binary, "--batch", "-j", str(jobs)], text=True, input=data)
        for (req, expected), value in zip(cases, out.splitlines(), strict=True):
            assert json.loads(value) == expected, (jobs, str(req)[:120], value, expected)
    print(f"{len(cases)} Lean loop evaluations agree with compiled OxCaml on 1 and 8 domains")
