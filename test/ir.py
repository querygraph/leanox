"""Compile in OxCaml and compare downstream #eval with reference Lean."""
from pathlib import Path
import os
import subprocess
import sys
import tempfile

checker, mode = sys.argv[1:]
examples = Path("../examples")


def run(*args, search=(), error=None):
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, search)))
    p = subprocess.run(args, env=env, capture_output=True, text=True, timeout=120)
    if (error is None and p.returncode) or (error and (p.returncode <= 0 or error not in p.stderr)):
        raise RuntimeError(f"{args}: {p.returncode}\n{p.stdout}{p.stderr}")
    return p.stdout.strip()


def flags(names):
    return [v for name in names.split() for v in ["--ir", name]]


def files(d):
    return {f.relative_to(d): f.read_bytes() for f in d.rglob("*.olean")}


def test(root):
    out = root / "out"
    wide = root / "Wide.lean"
    wide.write_text("".join(f"def f{i} (n : Nat) := n * n + {i}\n" for i in range(160))
                    + "def batch (x : Nat) := [" + ", ".join(f"f{i} x" for i in range(160)) + "]\n")
    modules = [
        (wide, "batch", "#eval (batch 7).reverse\n"),
        (examples / "Helpers.lean",
         "Helpers.pack Helpers.affine Helpers.indexed Helpers.maybe Helpers.defaultNat Helpers.nested "
         "Helpers.count Helpers.named", """
open Helpers
example : affine.finish 2 3 8 = 19 := rfl
example : nested.plus.twice 3 = 6 := rfl
example : fallback.go "x" ["y"] = "y" := rfl
#eval pack 10 [1,2,3,4]
#eval pack 3 [12]
#eval pack 5 []
#eval affine 31 7 19
#eval indexed 4 8
#eval maybe 11 [1,2,3]
#eval maybe 13 [1,0,3]
#eval defaultNat []
#eval nested 120
#eval count [7,8,9]
#eval named 17
"""),
        (Path("../proofs/Resolution.lean"),
         "Resolution.total Resolution.chooseAgain Resolution.create Resolution.boxed", """
open Resolution
open API (size step)
example : size [true, false] = 2 := rfl
example : step 40 = 41 := rfl
example : API.start = 12 := rfl
example : (create 7).key = 7 := rfl
example : boxed 1 = Box.wrap 1 := rfl
#eval total (List.range 50)
#eval chooseAgain (.second 35)
#eval chooseAgain .first
#eval (create 123).key
#eval (match boxed 27 with | .wrap n => n)
"""),
        (Path("../proofs/LocalRec.lean"), "LocalRec.digits LocalRec.localDigits", """
#eval LocalRec.digits 10 0 [1,2,3,4]
#eval LocalRec.localDigits 10 0 [1,2,3,4]
#eval LocalRec.digits 37 17 (List.range 30)
#eval LocalRec.localDigits 37 17 (List.range 30)
"""),
        (Path("../proofs/Ownership.lean"), "Ownership.trace", """
open Ownership
example : Op.casesOn (motive := fun _ => Nat) Op.take 10 20 30 40 = 20 := rfl
def code : Op → Nat
  | .read => 0
  | .take => 1
  | .retain => 2
  | .release => 3
#eval (plan [.borrow, .consume, .consume, .borrow]).map code
#eval (plan []).map code
#eval trace [true,false,true,false,false]
"""),
        (examples / "Native.lean", "sumSquares explicitId", """
def client (x : Nat) := sumSquares x (square x)
#eval client 100000000000000000000
#eval (List.range 64).map (sumSquares 8)
#eval (List.range 64).map square
#eval explicitId (List Nat) [1,2,3]
"""),
        (examples / "Actions.lean",
         "Actions.run Actions.recovered Actions.identity Actions.lazyDefault Actions.sequence "
         "Actions.typed Actions.select Actions.onMatch Actions.double Actions.unpack Actions.requireHead Actions.headOr "
         "Actions.ifPair Actions.bindHead Actions.updateIf Actions.liftedIf", """
open Actions
#eval run 0 5
#eval run 4 0
#eval run 4 1
#eval run 3 1
#eval run 2 9
#eval identity 3
#eval lazyDefault 18
#eval recovered 4 5
#eval recovered 0 20
#eval select 2
#eval onMatch 1
#eval typed 5
#eval sequence 0
#eval sequence 2
#eval double 0
#eval double 4
#eval unpack 0 2
#eval unpack 4 4
#eval unpack 3 4
#eval requireHead 0
#eval requireHead 5
#eval headOr []
#eval headOr [9, 2]
#eval ifPair (some (3, 6))
#eval ifPair none
#eval bindHead (some [4, 7])
#eval bindHead (some [])
#eval bindHead none
#eval updateIf 0
#eval updateIf 5
#eval liftedIf 3
#eval liftedIf 0
"""),
        (examples / "Outputs.lean", "Outputs.run Outputs.direct Choices.backtrack Methods.run DependentOutputs.run", """
import Lean
open Outputs Lean
run_meta do
  let env ← getEnv
  logInfo m!"{getOutParamPositions? env ``Decode} {getOutLevelParamPositions? env ``Decode}"
  let some e := (Meta.instanceExtension.getState env).instanceNames.find? ``costByDecoding
    | throwError "missing cost instance"
  logInfo m!"{e.synthOrder}"
  logInfo m!"{getOutParamPositions? env ``DependentOutputs.ReadKey}"
  let some via := (Meta.instanceExtension.getState env).instanceNames.find? ``DependentOutputs.viaRead
    | throwError "missing dependent output instance"
  logInfo m!"{via.synthOrder}"
  logInfo m!"{getReducibilityStatusCore env ``Flags == .reducible}"
  let readKey := ``DependentOutputs.ReadKey.mk
  logInfo m!"{hash (← Compiler.LCNF.getOtherDeclMonoType readKey)}"
  for f in (← Compiler.LCNF.getCtorLayout readKey).fieldInfo do
    let .object i t := f | throwError "expected a dependent dictionary field"
    logInfo m!"{i} {t}"
  let ctor := ``Methods.Transform.mk
  logInfo m!"{hash (← Compiler.LCNF.getOtherDeclMonoType ctor)}"
  for f in (← Compiler.LCNF.getCtorLayout ctor).fieldInfo do
    let .object i t := f | throwError "expected an object field"
    logInfo m!"{i} {t}"
#synth Cost Flags
#synth DependentOutputs.Score Bool
example : DependentOutputs.Score.score true = 9 := rfl
noncomputable def inferList (xs : List Bool) := Decode.decode xs
example : inferList [false,true] = [1,3] := rfl
example (xs : Flags) : Cost.cost xs = Measure.measure (Decode.decode xs) := rfl
example : Choices.Total.total 8 = 9 := rfl
#eval run [false,true,true]
#eval direct [true,false,true]
example : Methods.Transform.preserve (α := Bool) [true] = [true] := rfl
#eval Choices.backtrack 132
#eval DependentOutputs.run true
#eval DependentOutputs.run false
#eval Methods.run [3,4,7]
"""),
        (examples / "Arguments.lean",
         "Arguments.run Arguments.bump Arguments.sum Arguments.repeatDigit Arguments.offset", """
open Arguments
example : withMiddle (c := 3) (a := 8) (middle := 4) = 843 := rfl
example : Arguments.identity 7 = 7 := rfl
#eval run 2
#eval bump [3,8]
#eval sum (acc := 10) 100
#eval offset 5 (last := 9)
#eval repeatDigit (x := 8)
#eval (List.range 10).map (offset (step := 7))
"""),
        (examples / "Names.lean",
         " ".join("Names." + n for n in (
             "short full own resolved root dotted keyword escaped long scalar grin controls build "
             "hashed same joined unicode eqChar eqText last nesting classify describe classifyText "
             "fromText piped nested precedence").split()), """
open Names
#eval [short, full, own, (resolved 7).1, root, dotted, keyword, escaped, long]
#eval [scalar, grin]
#eval controls
#eval ([0,1,123,2^64,2^100] : List Nat).map fun n =>
  (build "x" n, hashed "x" n, same "x" n, same "y" n)
#eval joined "cat"
#eval joined "猫"
#eval [last, suffix (build "Hi" 17)]
#eval nesting
#eval depth (build "Hi" 2)
#eval [eqText "λ", eqText "β"]
#eval ([0,65,128512,55296,1114111,1114112,2^100] : List Nat).map fun n =>
  (unicode n, eqChar n)
open Lean
#eval [classify `Names.exampleValue, classify `Nat.add, classify `A.«b.c», classify `foo, classify (build "x" 100)]
#eval ["A", "add", "sub", "cat"].map fromText
#eval [describe "cat" '猫', describe "cat" 'a', describe "dog" '猫', describe "λ" 'λ', describe "" ' ']
#eval [piped [1,2,3], nested [4,5], classifyText "λ" 955]
#eval [precedence 1 0, precedence 2 0, precedence 2 3]
"""),
        (examples / "Arrays.lean",
         " ".join("Arrays." + n for n in (
             "triple empty size fill sum reversed small grow sliced two digits backwards "
             "window modify update checked fork fromList fromCtor labels first at? at! "
             "lookup nested lookup2 swap pack total choose atDefault").split()), """
#eval Arrays.triple 7
#eval Arrays.empty
#eval Arrays.size (Arrays.fill 100)
#eval Arrays.sum #[1,2,3,4]
#eval Arrays.reversed #[1,2,3,4]
#eval Arrays.small #[0,1,2,3,4,5]
#eval Arrays.grow #[1,2,3]
#eval Arrays.sliced #[1,2,3] 1 3
#eval [Arrays.two #[1], Arrays.two #[1,2], Arrays.two #[1,2,3]]
#eval Arrays.digits #[1,2,3,4] 1 4
#eval Arrays.backwards #[1,2,3,4] 4 1
#eval Arrays.window #[1,2,3,4,5] 1 4
#eval Arrays.modify #[1,2,3] 1 99
#eval Arrays.update #[1,2,3] 1 97
#eval Arrays.checked #[5,6] 1
#eval Arrays.fork 12
#eval Arrays.fromList [2,7]
#eval Arrays.fromCtor [3,6]
#eval Arrays.labels #["a","b"] "λ"
#eval Arrays.first 99
#eval Arrays.at? #[13,77] 1
#eval Arrays.at? #[13,77] 5
#eval Arrays.at! #[13,77] 0
#eval Arrays.atDefault #[13,77] 0 123
#eval Arrays.lookup #[9] 120
#eval Arrays.nested #[#[2],#[3,4]] 1 0
#eval Arrays.lookup2 #[#[2],#[3,4]] 4 3
#eval Arrays.swap #[1,2,3]
#eval (List.range 100).map fun i =>
  let xs := Arrays.triple i
  (Arrays.two (xs.pop), Arrays.sum (Arrays.update xs 0 0), xs[0]!)

#eval Arrays.total (Arrays.pack 7)
#eval Arrays.total ⟨#[1,2,3], 11⟩
#eval (Arrays.pack 4).values
#eval Arrays.choose 13 20 false
"""),
        (examples / "Inline.lean",
         " ".join("Inlining." + n for n in
                  "calculate constantCase dynamicCase gated nested usePartial guarded impossible accumulate doubleDown trim".split()), """
open Inlining
#eval (List.range 25).map calculate
#eval (List.range 10).map usePartial
#eval [gated 0, gated 1000000000000, nested 1, nested 0]
#eval [constantCase 0, dynamicCase false, dynamicCase true]
#eval [guarded 5, impossible 0]
#eval [accumulate 5 4611686018427387900, doubleDown 64 1, trim 12 3]
#eval choose 1 (2 ^ 1000000000000) 1
"""),
        (examples / "Defaults.lean", "Defaults.bounds Defaults.vacant", """
open Defaults
example : (default : Slot Empty) = .empty := rfl
example : (default : Pairing Nat Empty).item = 0 := rfl
example : (default : Location).pos.column = 7 := rfl
example : ({} : Window).high = 14 := rfl
example : ({width := 5 : Window}).high = 15 := rfl
#eval bounds 12
#eval vacant 19
#eval ({} : Window).high
#eval (default : Window).high
"""),
        (examples / "Anonymous.lean",
         "Anonymous.first Anonymous.original Anonymous.latest Anonymous.scaled Anonymous.offset Anonymous.compose "
         "Anonymous.attach", """
import Lean
open Anonymous
run_meta do
  Lean.logInfo m!"{hash (← Lean.Compiler.LCNF.getOtherDeclMonoType ``Anonymous.Offset.mk)}"
example : Measure Nat := instMeasureNat_1
example : Measure (Option Nat) := instMeasureOption
#eval first 5
#eval original 6
#eval latest 6
#eval scaled 7
#eval offset 10
#eval compose 10
#eval attach 7 8
example : success 7 = .ok 7 := rfl
"""),
        (examples / "BooleanEquality.lean", "Compare.same Compare.parity Compare.color", """
open Compare
example : ReflBEq (Tree Bool) := inferInstance
example : LawfulBEq (Tree Nat) := inferInstance
example (x y : Tree Nat) (h : (x == y) = true) : x = y := LawfulBEq.eq_of_beq h
#eval same 5 5
#eval same 6 4
#eval parity 6 4
#eval parity 5 4
#eval color .gray .orange
#eval color .gray .gray
"""),
        (examples / "Derived.lean", "Derived.compareLeaves Derived.comparePoints Derived.compareShade Derived.Tree.ctorIdx", """
open Derived
example : DecidableEq (Tree Nat) := inferInstance
example : DecidableEq Point := inferInstance
#eval compareLeaves 18446744073709551616 18446744073709551616
#eval compareLeaves 7 8
#eval comparePoints 10 11
#eval compareShade .dark .light
#eval Tree.ctorIdx (Tree.pair (.item 9) .empty)
#eval (List.range 32).map fun n =>
  decide (Tree.pair (.item n) (.item 4) = .pair (.item 5) (.item 4))
#eval decide (Tree.item 2 = .empty)
#eval decide (Point.mk 3 4 = Point.mk 3 4)
#eval decide (Shade.dark = Shade.dark)
"""),
        (examples / "Conditions.lean", "Conditions.gated Conditions.same Conditions.lazyPower Conditions.lazyBool Conditions.choose Conditions.pick Conditions.inRange", """
open Conditions
#eval (List.range 16).map gated
#eval same 5 3
#eval lazyPower 10000000
#eval lazyBool true 10000000
#eval choose false [1,2,3] [4,5,6]
#eval pick 1
#eval (List.range 32).map (inRange 3 7)
#eval (List.range 32).map (fun n => choose (inRange 3 7 n) [n,1] [n,2])
"""),
        (examples / "Shared.lean", "alias readStored thrice msg captured makePair usePair tuple3 middle sameAs bounded marked consWith pairWith", """
#eval alias 5
#eval (List.range 32).map readStored
#eval thrice 3
#eval msg
#eval captured 10 [1,2,3]
#eval usePair (makePair 10 90)
#eval middle (tuple3 10 17 30)
#eval sameAs 2 [1,2,3]
#eval bounded 10 4
def num : Token → Nat
  | .mark n => n
  | .just => 0
#eval (marked [1,2,3]).map num
#eval consWith 3 [[],[1],[2,4]]
#eval pairWith 5 [1,2,3]
"""),
        (examples / "Equations.lean", "factorial fib sumList sumDown reverseInto takeSecond weight treeExample isSmall decideNat vecSum vectorPair leftHeight shapeHeight", """
#eval (List.range 51).map factorial
#eval (List.range 21).map fib
#eval sumDown 30000 0
#eval sumList (List.range 5000)
#eval reverseInto [1,2,3] [4,5]
#eval (reverseInto (List.range 5000) []).length
#eval takeSecond [11,22,33]
#eval weight (.fork treeExample treeExample)
#eval (List.range 32).map fun n => weight (.fork (.leaf n) treeExample)
#eval [10000000000000000000000, 2, 1].map isSmall
#eval decideNat 0 1
#eval decideNat 0 0
#eval vecSum 2 (.cons 1 7 (.cons 0 9 .nil))
#eval vectorPair 500000000000000000000 999999999999999999999
#eval leftHeight (.more (fun n => if n == 0 then .more (fun _ => .stop) else .stop))
#eval shapeHeight
"""),
        (examples / "Classes.lean", "timesThree weighted foldSquares invertOrder tagged", """
#eval timesThree [1,2,3]
#eval foldSquares [3,4]
#eval weighted 7 6
#eval invertOrder [1,2,3]
#eval (tagged 999).value
"""),
        (examples / "Modules/Main.lean", "combined", """
open Series
def viaRecord (n : Nat) := (square n).value + (Triangles.triangle n).value
#eval viaRecord 5
#eval score ({ index := 7, value := 4 } : Sample)
#eval (List.range 128).map combined
#eval combined 5
#eval combined 5
#eval combined 20
""")]
    if mode == "native":
        for jobs in [1, 8]:
            for src, names, _ in modules:
                run(checker, "build", "--no-axioms", "-j", str(jobs), *flags(names), "-o", out, src)
            if jobs == 1:
                expected = files(out)
            else:
                assert expected == files(out) and len(expected) == 24
        for text, error in [
            ("noncomputable def bad : Nat := 0\ndef batch := bad\n", "noncomputable"),
            ("axiom bad : Nat\ndef batch := bad\n", "unsupported Lean IR reference"),
            ("def batch := Nat\n", "erased Lean IR entry"),
            ("def batch (x : Nat) := x.0\n", "invalid projection"),
            ("class Flag (α : Type) where\n  b : Bool\n"
             "class Uses (α : Type) [Flag α] where\n  n : Nat\n"
             "def batch {α : Type} [Flag α] (x : Uses α) := x\n", "unsupported Lean IR layout"),
            ("structure Packed where\n  b : Bool\ndef batch (x : Packed) := x\n", "unsupported Lean IR layout"),
        ]:
            wide.write_text(text)
            run(checker, "build", "--ir", "batch", "-o", out, wide, error=error)
            assert expected == files(out) and not list(out.glob(".leanox-*"))
        return

    std = root / "reference"
    std.mkdir()

    def reference(src, base):
        target = std / src.relative_to(base).with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        run("lean", "-R", base, "-o", target, src, search=[std])

    for src, names, tests in modules:
        run(checker, "build", "--no-axioms", "--oracle", "-j", "4", *flags(names), "-o", out, src)
        if src.stem == "Main":
            for m in ["Base", "Triangles", "Squares"]:
                reference(src.parent / "Series" / (m + ".lean"), src.parent)
        reference(src, src.parent)
        client = root / "Run.lean"
        if src.stem == "Inline":
            tests = """import Lean
open Lean Compiler
run_meta do
  for n in [`Inlining.twice, `Inlining.multiply, `Inlining.choose, `Inlining.classify, `Inlining.bump] do
    let some attr := getInlineAttribute? (← getEnv) n | throwError "missing inline attribute"
    let code : Nat := match attr with
      | .inline => 0 | .noinline => 1 | .macroInline => 2 | .inlineIfReduce => 3 | .alwaysInline => 4
    logInfo m!"{n} {code}"
""" + tests
        client.write_text(f"import {src.stem}\n{tests}")
        expected = run("lean", client, search=[std])
        actual = run("lean", client, search=[out])
        if not expected or expected != actual:
            raise RuntimeError(f"{src} reference {expected}, generated {actual}")

    # Compile both producers' binaries directly. The lazy branch would
    # exceed the runtime power limit if the attribute went missing.
    lib = Path(run("lean", "--print-prefix")) / "lib/lean"
    program = root / "inline"
    for producer in [std, out]:
        run(checker, "compile", "-I", lib, "-o", program, producer / "Inline.olean",
            "Inlining.gated", "Inlining.guarded", "Inlining.impossible")
        assert run(program, "Inlining.gated", "1000000000000") == "37"
        for fn, arg, message in [("guarded", "0", "α is zero"),
                                 ("impossible", "5", "unreachable code has been reached")]:
            lines = (examples / "Inline.lean").read_text().splitlines()
            i = next(i for i, l in enumerate(lines) if l.startswith("def " + fn + " "))
            col = lines[i].index("panic!" if fn == "guarded" else "unreachable!")
            p = subprocess.run([program, "Inlining." + fn, arg], capture_output=True, text=True, check=True)
            assert p.stdout.strip() == "0"
            assert p.stderr.strip() == f"PANIC at Inlining.{fn} Inline:{i+1}:{col}: {message}", p.stderr

    # Direct course-of-values execution avoids exponential recomputation.
    client.write_text("import Equations\n#eval fib 100\n")
    assert run("lean", client, search=[out]) == "354224848179261915075"
    library, app = root / "library", root / "app"
    mixed = examples / "Mixed"
    exports = flags("Sample.state Sample.weight Bump.bump bumpNat otherBump")
    run(checker, "build", "--oracle", "-I", lib, *exports, "-o", library, mixed / "Library/Alternate.lean")
    run(checker, "build", "--oracle", "-I", library, "-I", lib, "--ir", "result",
        "-o", app, mixed / "App/Main.lean")
    client.write_text("import Main\n#eval result 5\n#eval (List.range 10).map result\n#eval Bump.bump 7\n")
    expected = "8\n[3, 4, 5, 6, 7, 8, 9, 10, 11, 12]\n9"
    assert run("lean", client, search=[app, library]) == expected
    # Lean may inline record projections and omit their executable bodies.
    base = mixed / "Library"
    for name in ["Shapes", "Alternate"]:
        reference(base / (name + ".lean"), base)
    run(checker, "build", "--oracle", "-I", std, "-I", lib, "--ir", "result",
        "-o", app, mixed / "App/Main.lean")
    assert run("lean", client, search=[app, std]) == expected
    print(f"Lean interpreter outputs agree for {len(modules)} source projects and the mixed project returns 8")


with tempfile.TemporaryDirectory() as tmp:
    test(Path(tmp))
