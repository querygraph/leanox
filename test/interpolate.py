"""Check generated programs against Lean's interpolation macros."""
import json
from pathlib import Path
from subprocess import check_output, run
import sys
import tempfile

reference = r"""
open Lean Interpolate

def emit (name : String) (args : List Json) (s : String) : IO Unit :=
  IO.println (Json.arr #[Json.arr ((toJson ("Interpolate." ++ name) :: args).toArray),
                         toJson s]).compress

def main : IO Unit := do
  emit "empty" [] empty
  emit "literal" [] literal
  for n in List.range 64 ++ [2^62, 2^64, 2^130+1] do
    let arg := [toJson n]
    emit "embedded" arg (embedded n)
    emit "quoted" arg (quoted n)
    emit "record" arg (record n)
    emit "shadow" arg (shadow n)
    emit "custom" arg (custom n)
    emit "formatted" arg (formatted n)
    emit "numbers" [toJson n, toJson (n*n)] (numbers n (n*n))
    for s in ["", "a", "\"\\", "猫λ", "😄\n", "{0}", "\x00"] do
      emit "repeated" [toJson s] (repeated s)
      let pieces := [":", s, toString n, "λ", s]
      for (name, result) in [("appendEach", Interpolation.appendEach pieces s),
                             ("join", Interpolation.join pieces s)] do
        IO.println (Json.arr #[Json.arr #[toJson ("Interpolation." ++ name),
                   toJson pieces, toJson s], toJson result]).compress
      for b in [true,false] do
        emit "describe" [toJson s,toJson n,toJson b] (describe s n b)
"""

with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    src = root / "Test.lean"
    example = Path("../examples/Interpolate.lean")
    source = example.read_text() + "\n" + Path("../proofs/Interpolation.lean").read_text()
    src.write_text("import Lean\n" + source + reference)
    cases = [json.loads(s) for s in check_output(["lean", "--run", src], text=True).splitlines()
             if s.startswith("[[")]
    assert len(cases) == 2816, len(cases)
    src.write_text(source)
    program = root / "strings"
    seed = root / "strings.ndjson"
    seed.write_bytes(check_output(["sh", "../tools/prelude.sh", "instAppendString",
                                   "instToStringString", "instToStringBool", "Std.ToFormat.format",
                                   "Std.instToFormatString", "instToFormatOfToString",
                                   "String.append_assoc"]))
    names = sorted({args[0] for args, _ in cases})
    run([sys.argv[1], "compile", "--native", "--oracle", "--prelude", seed,
         "-j", "8", "-o", program, src, *names], check=True)
    data = "".join(json.dumps(req, ensure_ascii=False) + "\n" for req, _ in cases)
    for j in ("1", "8"):
        lines = check_output([program, "--batch", "-j", j], input=data, text=True).splitlines()
        for line, (req, expected) in zip(lines, cases, strict=True):
            assert json.loads(line) == expected, (req, line, expected)
            if req[0].startswith("Interpolation."):
                assert expected == req[2] + "".join(req[1])
    print(f"{len(cases)} interpolation and joining results match Lean on one and eight domains")
