"""Run the same array operations in Lean and in the generated OxCaml program."""
import json
from pathlib import Path
from subprocess import check_output, run
import sys
import tempfile

reference = r"""
open Lean Arrays ParallelArrays

def emit [ToJson α] (name : String) (args : List Json) (result : α) : IO Unit :=
  IO.println (Json.arr #[Json.arr ((Json.str name :: args).toArray), toJson result]).compress

def main : IO Unit := do
  for b in [true, false] do
    emit "Arrays.choose" [toJson 42, toJson 7, toJson b] (Arrays.choose 42 7 b)
  emit "Arrays.empty" [] Arrays.empty
  let ns : List Nat := [0, 1, 2, 3, 4, 8, 11, 2^100]
  for xs in [#[], #[8], #[1,2], #[1,0,2,0], #[0,0,0,0,0], #[2^100,7,9], Array.range 11] do
    let a := [toJson xs]
    emit "Arrays.sum" a (Arrays.sum xs)
    emit "Arrays.size" a (Arrays.size xs)
    emit "Arrays.grow" a (grow xs)
    emit "Arrays.fromList" a (fromList xs.toList)
    emit "Arrays.fromCtor" a (fromCtor xs.toList)
    emit "Arrays.swap" a (Arrays.swap xs)
    emit "Arrays.small" a (small xs)
    emit "Arrays.reversed" a (reversed xs)
    emit "Arrays.two" a (two xs)
    for i in ns do
      let b := a ++ [toJson i]
      emit "Arrays.checked" b (checked xs i)
      emit "Arrays.lookup" b (Arrays.lookup xs i)
      emit "Arrays.modify" (b ++ [toJson 15]) (Arrays.modify xs i 15)
      emit "Arrays.update" (b ++ [toJson 15]) (Arrays.update xs i 15)
      emit "ParallelArrays.listLookup" b (listLookup xs.toList i)
      if i < xs.size then emit "Arrays.at!" b (Arrays.at! xs i)
      for j in ns do
        let c := b ++ [toJson j]
        emit "Arrays.window" c (Arrays.window xs i j)
        emit "Arrays.digits" c (digits xs i j)
        emit "Arrays.backwards" c (backwards xs i j)
        emit "Arrays.sliced" c (sliced xs i j)
        emit "ParallelArrays.anyZero" c (anyZero xs i j)
        emit "ParallelArrays.allZero" c (allZero xs i j)
  let rows : Array (Array Nat) := #[#[], #[3,4], #[1,2,3]]
  emit "ParallelArrays.nested" [toJson rows] (ParallelArrays.nested rows)
  for i in ns do
    emit "Arrays.first" [toJson i] (Arrays.first i)
    emit "Arrays.triple" [toJson i] (triple i)
    emit "Arrays.listFirst" [toJson i, toJson 42] (listFirst i 42)
    for j in ns do
      emit "Arrays.lookup2" [toJson rows, toJson i, toJson j] (lookup2 rows i j)
  for n in [0,1,17,2048,2049,32783] do
    emit "Arrays.fill" [toJson n] (fill n)
    emit "ParallelArrays.stable" [toJson n] (stable n)
    emit "ParallelArrays.checksum" [toJson n, toJson 5] (checksum n 5)
    emit "ParallelArrays.transform" [toJson (Array.range n), toJson 2] (transform (Array.range n) 2)
  let labels := #["", "λ", "😀"]
  emit "Arrays.labels" [toJson labels, toJson "猫"] (Arrays.labels labels "猫")
"""

def batch(exe, cases, jobs):
    data = "".join(json.dumps(req, ensure_ascii=False) + "\n" for req, _ in cases)
    got = check_output([exe, "--batch", "-j", str(jobs)], input=data, text=True).splitlines()
    assert len(got) == len(cases), (len(got), len(cases))
    for (req, expected), actual in zip(cases, got):
        if json.loads(actual) != expected:
            raise AssertionError((jobs, str(req)[:200], str(expected)[:200], actual[:200]))


with tempfile.TemporaryDirectory() as temp:
    base = Path(temp)
    src = base / "Compare.lean"
    checker = sys.argv[1]
    prelude = base / "arrays.ndjson"
    prelude.write_bytes(check_output(["sh", "../tools/arrays.sh"]))
    # Execute the splitting model from the proof alongside the optimized
    # traversals. Check both against a separate Python calculation.
    proof = base / "proof.ndjson"
    proof.write_bytes(check_output(["sh", "../tools/arrays.sh", "--proof"]))
    src.write_text(Path("../proofs/ArrayChunks.lean").read_text() + """
namespace ArrayChunks

def double (x : Nat) := x * 2
def odd (x : Nat) := x % 2 == 1
def model (xs : Array Nat) (g : Nat) :=
  let tree := pieces xs g (count g xs.size)
  (collect (Array.map double) tree, collect (fun ys => ys.filter odd) tree)
def direct (xs : Array Nat) := (xs.map double, xs.filter odd)

end ArrayChunks
""")
    model = base / "model"
    run([checker, "compile", "--native", "--oracle", "-j", "8", "--prelude", proof,
         "-o", model, src, "ArrayChunks.model", "ArrayChunks.direct"], check=True)
    for n in (0, 1, 15, 16, 17, 2048, 2049, 4096, 4101, 32783):
        xs = list(range(n))
        expected = [[2*x for x in xs], xs[1::2]]
        grains = [1, 2, 4, 5, 16] if n <= 17 else [1024, (n+31)//32, n, n+1]
        calls = [(["ArrayChunks.model", xs, g], expected) for g in grains]
        calls.append((["ArrayChunks.direct", xs], expected))
        for jobs in (1, 8):
            batch(model, calls, jobs)
            batch(model, calls[-1:], jobs)
    native = Path("../examples/Arrays.lean")
    parallel = Path("../examples/ParallelArrays.lean")
    src.write_text("import Lean\n" + native.read_text() + "\n" + parallel.read_text() + reference)
    output = check_output(["lean", "--run", src], text=True)
    cases = [json.loads(line) for line in output.splitlines() if line.startswith("[[")]
    assert len(cases) == 3169, len(cases)
    # Compare the observable result and the error message. Lean also emits
    # a platform-dependent backtrace, which the OxCaml runtime omits.
    src.write_text(native.read_text() + """
def main : IO Unit := do
  IO.println (Arrays.at! #[1] 11)
  IO.println (Arrays.atDefault #[21] (2^100) 123)
  IO.println (Arrays.atDefault #[21] 0 123)
""")
    bounds = run(["lean", "--run", src], text=True, capture_output=True, check=True)
    errors = [line for line in bounds.stderr.splitlines() if line.startswith("Error:")]
    assert errors == ["Error: index out of bounds"] * 2
    for family, path, flags in [("Arrays", native, ["--no-axioms"]),
                                ("ParallelArrays", parallel, ["--prelude", prelude])]:
        exe = base / family
        group = [(req, result) for req, result in cases if req[0].startswith(family + ".")]
        roots = {req[0] for req, _ in group}
        if family == "Arrays":
            roots.update(["Arrays.fork", "Arrays.atDefault"])
        else:
            roots.add("ParallelArrays.warnings")
            # The same executable has independent pure and diagnostic roots.
            code = base / "generated.ml"
            run([checker, "compile", "--native", *flags, "--emit-ml", "-o", code, path,
                 *sorted(roots)], check=True)
            source = code.read_text()
            assert '"ParallelArrays.checksum",([Natural;Natural],true,' in source
            assert '"ParallelArrays.warnings",([Natural],false,' in source
        run([checker, "compile", "--native", "--oracle", *flags, "-j", "8",
             "-o", exe, path, *sorted(roots)], check=True)
        for jobs in (1, 8):
            batch(exe, group, jobs)
            if family == "Arrays":
                inputs = [["Arrays.at!", [1], 11], ["Arrays.atDefault", [21], 2**100, 123],
                          ["Arrays.atDefault", [21], 0, 123]]
                probe = run([exe, "--batch", "-j", str(jobs)], check=True, text=True,
                            input="".join(json.dumps(x) + "\n" for x in inputs), capture_output=True)
                assert probe.stdout == bounds.stdout
                assert probe.stderr.splitlines() == errors
                # Multiple requests push into the same global prefix with spare capacity.
                prefix = [1,2,3,4]
                forks = [(["Arrays.fork", i], [prefix+[i], [prefix+[i+2], prefix]])
                         for i in range(4101)]
                batch(exe, forks, jobs)
            else:
                warnings = run([exe, "-j", str(jobs), "ParallelArrays.warnings", "8193"],
                               text=True, capture_output=True, check=True)
                expected = list(range(8193))
                expected[4096] = expected[8192] = 0
                assert json.loads(warnings.stdout) == expected
                assert [s.split()[-1] for s in warnings.stderr.splitlines()] == ["start", "middle", "end"]
                # One request gets the whole budget. Several simultaneous requests
                # share it. Exercise both paths around the parallelism threshold.
                for case in group:
                    if case[0][0] in ("ParallelArrays.stable", "ParallelArrays.checksum",
                                      "ParallelArrays.transform"):
                        batch(exe, [case], jobs)
                rows = [[i, i+1] for i in range(5000)]
                nested = (["ParallelArrays.nested", rows], [[i+1,i+2] for i in range(5000)])
                batch(exe, [nested] * 2, jobs)
                # A full batch releases its workers before the final two
                # requests spend the remaining budget inside array maps.
                batch(exe, [(["ParallelArrays.nested", []], [])] * 4096 + [nested] * 2, jobs)
    print(f"{len(cases)} array results match Lean, shared prefixes preserved on one and eight domains")
