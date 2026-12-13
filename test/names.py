"""Compare native name, string and character operations with Lean's runtime."""
import json
from pathlib import Path
from subprocess import run
import sys
import tempfile

reference = r"""
open Lean Names

def pieces : Name → List Json
  | .anonymous => []
  | .num p i => pieces p ++ [toJson i]
  | .str p s => pieces p ++ [toJson s]

def emit [ToJson α] (fn : String) (args : List Json) (v : α) : IO Unit :=
  IO.println (Json.arr #[Json.arr ((Json.str ("Names." ++ fn) :: args).toArray), toJson v]).compress

def main : IO Unit := do
  for (key, n) in [("short", short), ("full", full), ("own", own), ("root", root),
                   ("keyword", keyword), ("escaped", escaped), ("dotted", dotted), ("long", long)] do
    emit key [] (pieces n)
  for n in [Name.anonymous, full, `Nat.add, `A.«b.c», `A.b.c, `A.«2», .num `A 2, long, dotted] do
    emit "classify" [toJson (pieces n)] (classify n)
    emit "depth" [toJson (pieces n)] (depth n)
    emit "suffix" [toJson (pieces n)] (suffix n)
  emit "controls" [] (controls.map String.singleton)
  let words := ["", "x", "X", "add", "cat", "λ", "猫", "😀", "a.b", "123", "café", "café", "a\nb"]
  let ns : List Nat := [0, 1, 2, 3, 17, 65, 123, 955, 29483, 55295, 55296, 57343, 57344,
                         128512, 1114111, 1114112, 2^63, 2^64-1, 2^64, 2^100]
  for i in ns do
    emit "unicode" [toJson i] (unicode i)
    emit "eqChar" [toJson i] (eqChar i)
    for j in ns do
      emit "precedence" [toJson i, toJson j] (precedence i j)
  for s in words do
    emit "joined" [toJson s] (pieces (joined s))
    emit "fromText" [toJson s] (fromText s)
    emit "eqText" [toJson s] (eqText s)
    for i in ns do
      let args := [toJson s, toJson i]
      let name := build s i
      emit "hashed" args (hashed s i)
      emit "same" args (same s i)
      emit "build" args (pieces name)
      emit "classify" [toJson (pieces name)] (classify name)
      emit "describe" [toJson s, toJson (String.singleton (Char.ofNat i))] (describe s (Char.ofNat i))
      emit "classifyText" args (classifyText s i)
  for n in [0,1,2,12,57] do
    let xs := List.range n
    emit "piped" [toJson xs] (piped xs)
    emit "nested" [toJson xs] (nested xs)
"""


def reference_cases(example, src):
    src.write_text("import Lean\n" + example.read_text() + reference)
    oracle = run(["lean", "--run", src], capture_output=True, text=True)
    if oracle.returncode or oracle.stderr:
        raise RuntimeError(oracle.stdout[:1000] + oracle.stderr[:1000])
    cases = [json.loads(s) for s in oracle.stdout.splitlines() if s.startswith("[[")]
    assert len(cases) == 2085, len(cases)
    return cases


def main(checker, base):
    example = Path("../examples/Names.lean")
    src = base / "Compare.lean"
    cases = reference_cases(example, src)
    # Run the model checked by both kernels across the real JSON boundary.
    proof = Path("../proofs/NameParts.lean")
    src.write_text(proof.read_text() + """
open NameParts
def roundTrip (n : Lean.Name) := decode (encode n []) .anonymous
""")
    model = base / "model"
    run([checker, "compile", "--native", "--oracle", "--no-axioms", "-j", "8",
         "-o", model, src, "roundTrip"], check=True)
    names = [r[1] for r, _ in cases if r[0] == "Names.classify"]
    data = "".join(json.dumps(["roundTrip", n]) + "\n" for n in names)
    p = run([model, "--batch", "-j", "8"], input=data, text=True, capture_output=True, check=True)
    assert list(map(json.loads, p.stdout.splitlines())) == names
    exe = base / "names"
    run([checker, "compile", "--native", "--no-axioms", "--oracle", "-j", "8",
         "-o", exe, example, *sorted({r[0] for r, _ in cases})], check=True)
    count = len(cases)
    # Two full batches and a tail small enough to use nested parallelism.
    cases = (cases * 4)[:8195]
    data = "".join(json.dumps(r, ensure_ascii=False) + "\n" for r, _ in cases)
    for jobs in (1, 8):
        p = run([exe, "--batch", "-j", str(jobs)], input=data, text=True, capture_output=True)
        if p.returncode or p.stderr:
            raise RuntimeError(p.stderr[:1000])
        for (request, expected), out in zip(cases, p.stdout.split("\n")[:-1], strict=True):
            assert json.loads(out) == expected, (request, expected, out)
    for bad in [["describe", "", ""], ["describe", "", "aa"], ["describe", "", "é"],
                ["classify", [-1]], ["classify", [True]], ["depth", "a.b"]]:
        p = run([exe, "Names." + bad[0], *map(json.dumps, bad[1:])], capture_output=True)
        assert p.returncode > 0, bad
    p = run([exe, "--batch", "-j", "8"], input=data + "[]\n{}\n", text=True, capture_output=True)
    assert p.returncode > 0 and "line 8196:" in p.stderr, p.stderr
    assert len(p.stdout.splitlines()) == 8192
    print(f"{count} name, Unicode and pipeline results match Lean on one and eight domains")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        main(sys.argv[1], Path(tmp))
