"""Compare operator elaboration, coercions and lazy calls with Lean."""
import json
from pathlib import Path
from subprocess import check_output, run
import sys
import tempfile

example = Path("../examples/Operators.lean")
checker = sys.argv[1]
numbers = ["run", "shifts", "mappedList"]
options = ["step", "mapped", "pipeline", "backwards", "applyBoth", "keepFirst",
           "keepLast", "fallback", "composed", "reversed", "flags", "lazyAlt",
           "lazySeq", "lazyAnd", "lazyOr"]
reference = r"""
open Lean

def emit [ToJson α] (name : String) (n : Nat) (x : α) : IO Unit :=
  IO.println (Json.arr #[Json.arr #[Json.str ("Operators." ++ name), toJson n], toJson x]).compress

def main : IO Unit := do
  for n in [0, 1, 2, 7, 255, 2^63, 2^125 + 3] do
"""

with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    names = numbers + options
    calls = "".join(f'    emit "{name}" n (Operators.{name} n)\n' for name in names)
    path = root / "Compare.lean"
    path.write_text("import Lean\n" + example.read_text() + reference + calls)
    cases = [json.loads(line) for line in check_output(["lean", "--run", path]).splitlines()]
    assert len(cases) == 7 * len(names)
    binary = root / "operators"
    run([checker, "compile", "--native", "--no-axioms", "--oracle", "-j", "8", "-o", binary,
         example, *("Operators." + name for name in names)], check=True)
    data = "".join(json.dumps(req) + "\n" for req, _ in cases)
    for jobs in (1, 8):
        out = check_output([binary, "--batch", "-j", str(jobs)], text=True, input=data)
        for (req, expected), value in zip(cases, out.splitlines(), strict=True):
            if req[0].split(".")[-1] in options:
                expected = ({"ctor": "Option.none", "fields": []} if expected is None
                            else {"ctor": "Option.some", "fields": [expected]})
            assert json.loads(value) == expected, (jobs, req, value, expected)
    print(f"{len(cases)} Lean operator evaluations agree with compiled OxCaml on 1 and 8 domains")

    # These Nat instances use propext. Exercise them outside the standalone core.
    prelude = root / "bitwise.ndjson"
    prelude.write_bytes(check_output(["sh", "../tools/prelude.sh", "Nat.instAndOp",
                                      "Nat.instOrOp", "Nat.instXorOp"]))
    bits = root / "Bitwise.lean"
    bits.write_text("def mask (n : Nat) := n ||| 3 ^^^ n &&& 5\n"
                    "theorem mask_ok : mask 5 = 7 := rfl\n")
    run(["lean", bits], check=True)
    run([checker, "native", "--prelude", prelude, "--oracle", bits], check=True)
