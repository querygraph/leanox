"""Compare the compiled formatter and hashes to Lean's native implementations."""
import json
import os
from pathlib import Path
from subprocess import check_output, run
import sys
import tempfile

reference = r"""
open Lean

def emit [ToJson α] (name : String) (args : List Json) (result : α) : IO Unit :=
  IO.println (Json.arr #[Json.arr ((Json.str name :: args).toArray), toJson result]).compress

def main : IO Unit := do
  let strings := ["", "text", "例😊\nvv", "X\n\ny", "multi\nline\n", "αβγ→δ", "𝄞",
                  "0123456789abcdef", String.singleton (Char.ofNat 0)]
  for s in strings do
    emit "Display.rebuild" [toJson s] (Display.rebuild s)
    emit "Display.labelHash" [toJson s] (Display.labelHash s)
  for w in [0:140] do
    let args := [toJson 12, toJson w]
    emit "Display.showReport" args (Display.showReport 12 w)
    emit "Display.showDirect" args (Display.showDirect 12 w)
    for s in strings do
      let i := w % 4
      let c := w % 7
      emit "Display.lines" [toJson s, toJson w, toJson i, toJson c] (Display.lines s w i c)
  let ns : List Nat := [0, 1, 42, 2^32, 2^63-1, 2^63, 2^64-1, 2^64, 2^100+1, 10^100]
  for x in ns do
    emit "Display.showTree" [toJson x] (Display.showTree x)
    emit "Display.treeHash" [toJson x] (Display.treeHash x)
    emit "Checking.boxed" [toJson x] (Checking.boxed x)
    for y in ns do
      let args := [toJson x, toJson y]
      emit "Display.mix" args (Display.mix x y)
      emit "Checking.showChain" args (Checking.showChain x y)
      emit "Checking.hashChain" args (Checking.hashChain x y)
  for xs in [[], [1], ns, ns.reverse, List.range 128] do
    emit "Display.sequenceHash" [toJson xs] (Display.sequenceHash xs)
"""

with tempfile.TemporaryDirectory() as temp:
    src = Path(temp) / "DisplayTest.lean"
    exe = Path(temp) / "display"
    display = Path("../examples/Display.lean").read_text()
    combined = (display + "\n" +
                Path("../proofs/Representation.lean").read_text())
    src.write_text("import Lean\n" + combined + reference)
    cases = [json.loads(line) for line in check_output(["lean", "--run", src], text=True).splitlines()
             if line.startswith("[[")]
    assert len(cases) == 1893, len(cases)
    src.write_text(combined)
    roots = sorted({request[0] for request, _ in cases})
    run([sys.argv[1], "compile", "--native", "--no-axioms", "-j", "8", "-o", exe, src, *roots],
        check=True)
    data = "".join(json.dumps(request, ensure_ascii=False) + "\n" for request, _ in cases)
    for jobs in ("1", "8"):
        results = check_output([exe, "--batch", "-j", jobs], input=data, text=True).splitlines()
        assert len(results) == len(cases), len(results)
        for (request, expected), actual in zip(cases, results):
            assert json.loads(actual) == expected, (jobs, request, expected, actual)
    print(f"{len(cases)} hashes and formatted values match Lean on one and eight domains")

    # Compare generated public interfaces and the instance dictionary bodies.
    # Only the compiler test above needs executable code.
    base = Path(temp)
    families = base / "Families.lean"
    families.write_text("""module
prelude
public import Init.Data.Repr
public import Init.Data.Hashable
public section
""" + display.split("def sample", 1)[0] + "end Display\n")
    lib = Path(check_output(["lean", "--print-prefix"], text=True).strip()) / "lib/lean"
    out, ref = base / "out", base / "Families.olean"
    run(["lean", "-R", base, "-o", ref, families], check=True)
    run([sys.argv[1], "build", "--oracle", "-j", "8", "-R", base, "-I", lib,
         "-o", out, families], check=True)
    instances = [f"Display.inst{cls}{name}" for name in ("Tree", "Report")
                 for cls in ("Repr", "Hashable")]
    methods = [inst + (".hash" if "Hashable" in inst else ".repr") for inst in instances]
    run(["lean", "--run", "Stock.lean", out / ref.name, ref, *methods, "--bodies", *instances],
        check=True)
    client = base / "Client.lean"
    client.write_text("""import Families
#synth Repr (Display.Tree Nat)
#synth Hashable (Display.Report Nat)
noncomputable example : UInt64 := hash (Display.Report.mk 1 false)
""")
    run(["lean", client], env=dict(os.environ, LEAN_PATH=str(out)), check=True)
