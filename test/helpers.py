"""Local recursive definitions through Lean and generated OxCaml."""
import json
from pathlib import Path
from subprocess import run
import sys
import tempfile

reference = """
open Lean Helpers LocalRec

def emit [ToJson α] (fn : String) (args : List Json) (v : α) : IO Unit :=
  IO.println (Json.arr #[Json.arr ((Json.str fn :: args).toArray), toJson v]).compress

def main : IO Unit := do
  for n in [0,1,2,3,4,7,8,15,16,31,32,63] do
    for i in List.range 9 do
      let xs := (List.range n).map (fun x => (x * 7 + i) % 17)
      let js := toJson xs
      emit "Helpers.count" [js] (count xs)
      emit "Helpers.defaultNat" [js] (defaultNat xs)
      emit "Helpers.maybe" [toJson i, js] ((maybe i xs).getD 99)
      emit "Helpers.compareNat" [toJson i, js] (compareNat i xs)
      emit "Helpers.nested" [toJson n] (nested n)
      emit "Helpers.named" [toJson i] (named i)
      emit "Helpers.outer" [toJson i] (outer i)
      emit "Helpers.indexed" [toJson i,toJson n] (indexed i n)
      emit "Helpers.changing" [toJson n,toJson i] (changing n i)
      emit "Helpers.doubling" [toJson n,toJson i] (doubling n i)
      for base in [0,1,2,10,257,2^65+1] do
        let loop := [toJson base, toJson n, toJson i]
        emit "LocalRec.repeatAdd" loop (repeatAdd base n i)
        emit "Helpers.shifted" loop (shifted base n i)
        emit "Helpers.rolling" [toJson base,toJson (i * 19),toJson n,toJson i]
          (rolling base (i * 19) n i)
        let args := [toJson base, toJson i, js]
        emit "LocalRec.digits" args (digits base i xs)
        emit "LocalRec.localDigits" args (localDigits base i xs)
        emit "Helpers.pack" [toJson base,js] (pack base xs)
        emit "Helpers.affine" [toJson base,toJson i,toJson n] (affine base i n)
        emit "Helpers.affine.finish" [toJson base,toJson i,toJson n] (affine.finish base i n)
"""


def test(checker, work):
    source = work / "Combined.lean"
    declarations = Path("../examples/Helpers.lean").read_text() + "\n" + Path("../proofs/LocalRec.lean").read_text()
    source.write_text("import Lean\n" + declarations + reference)
    oracle = run(["lean", "--run", source], text=True, capture_output=True)
    if oracle.returncode or oracle.stderr:
        raise RuntimeError(oracle.stdout[:1000] + oracle.stderr[:1000])
    cases = [json.loads(s) for s in oracle.stdout.splitlines() if s.startswith("[[")]
    assert len(cases) == 6264
    source.write_text(declarations)
    exe = work / "helpers"
    roots = sorted({req[0] for req, _ in cases} | {"LocalRec.repeatRight"})
    run([checker, "compile", "--native", "--no-axioms", "--oracle", "-j", "8",
         "-o", exe, source, *roots], check=True)
    data = "".join(json.dumps(req) + "\n" for req, _ in cases)
    for jobs in (1, 8):
        p = run([exe, "--batch", "-j", str(jobs)], text=True, input=data, capture_output=True, check=True)
        assert not p.stderr, p.stderr[:300]
        for (req, expected), line in zip(cases, p.stdout.splitlines(), strict=True):
            actual = json.loads(line)
            if req[0] == "Helpers.maybe":
                expected = ({"ctor": "Option.none", "fields": []} if expected == 99 else
                            {"ctor": "Option.some", "fields": [expected]})
            assert actual == expected, (req, expected, actual)
        # A literal loop of this size cannot finish. Check both orders
        # of addition, the terminal continuation and the zero case.
        large = []
        for inc in [0, 1, 2**62-1, 2**62, 2**100]:
            for n in [0, 1, 2**62+3, 2**120]:
                for seed in [0, 2**90+1]:
                    total = seed + inc * n
                    large.append((["LocalRec.repeatAdd", inc, n, seed], total))
                    large.append((["LocalRec.repeatRight", inc, n, seed], total))
                    large.append((["Helpers.shifted", inc, n, seed], total * 2 + 3))
        data_big = "".join(json.dumps(req) + "\n" for req, _ in large)
        p = run([exe, "--batch", "-j", str(jobs)], text=True, input=data_big, timeout=10,
                capture_output=True, check=True)
        assert list(map(int, p.stdout.splitlines())) == [v for _, v in large]
    print(f"{len(cases)} local recursive calls match Lean on one and eight domains")


with tempfile.TemporaryDirectory() as tmp:
    test(sys.argv[1], Path(tmp))
