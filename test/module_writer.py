"""Check the writer without a Lean installation and with a real Lean client."""
from pathlib import Path
import os
import subprocess
import sys
import tempfile

checker, mode, *comparators = sys.argv[1:]
examples = Path("../examples")


def run(*args, env=None, error=None):
    p = subprocess.run(args, capture_output=True, env=env, text=True)
    if (error is None and p.returncode) or (error and (not p.returncode or error not in p.stderr)):
        raise RuntimeError(f"{args}: {p.returncode}\n{p.stdout}{p.stderr}")
    return p.stdout.strip()


def snapshot(path):
    return {f.relative_to(path): f.read_bytes() for f in path.rglob("*.olean")}


def test(root):
    source, out = root / "src", root / "out"
    source.mkdir()
    entry = source / "Wide.lean"
    huge = 1844674407370955161600001
    entry.write_text("def explicitId.{u} (α : Sort u) (x : α) := x\n"
                     + "".join(f"def item{i} : Nat := {i}\n" for i in range(192))
                     + f'def huge : Nat := {huge}\ndef limit : Nat := 9223372036854775807\n'
                     + 'def textα : String := "🌙✓λ"\n')
    project = examples / "Modules/Main.lean"
    files = [entry, project, examples / "Classes.lean", examples / "Sections.lean",
             Path("../proofs/Relocation.lean"), Path("../proofs/BooleanEquality.lean")]
    if mode == "native":
        for jobs in [1, 8]:
            for f in files:
                run(checker, "build", "--no-axioms", "-j", str(jobs), "-o", out, f)
            if jobs == 1:
                original = snapshot(out)
            else:
                assert original == snapshot(out) and len(original) == 9
        marker = out / "Series/Base.olean.private"
        marker.touch()
        run(checker, "build", "-o", out, project, error="companion files")
        entry.write_text("axiom bad : False\n")
        run(checker, "build", "--no-axioms", "-o", out, entry, error="disallowed axiom")
        assert snapshot(out) == original and not list(out.glob(".leanox-*"))
        entry.write_text("prelude\ninductive Bit where\n  | off\n  | on\ndef lit := Bit.on\n")
        run(checker, "build", "-o", out, entry)
        run(checker, "check", "--no-axioms", out / "Wide.olean")
        return

    lib = Path(run("lean", "--print-prefix")) / "lib/lean"
    env = dict(os.environ, LEAN_PATH=str(out))
    binders = source / "BinderChecks.lean"
    good = Path("data/BinderChecks.lean").read_text()
    binders.write_text(good)
    run("lean", binders)
    build = [checker, "build", "-I", lib, "-o", root / "binders"]
    run(*build, "--oracle", binders)
    # Reject variable capture, an unlisted simp rule and a mismatched named argument.
    for before, after, theorem in [
        ("f (x + 1) (y + 1)", "f (y + 1) (x + 1)", "nested"),
        ("simp only [slide]", "simp only [Nat.add_zero]", "nested"),
        ("a := (0", "a := (1", "viaPartial"),
    ]:
        assert before in good
        binders.write_text(good.replace(before, after, 1))
        run(*build, binders, error=f"{theorem}: simp left an unsolved goal")

    sums = source / "Sums.lean"
    sums.write_text("""prelude
import Init.Core
def nested : Nat⊕Bool×Nat⊕Nat := .inr (.inl (true, 3))
def sorts : True ×' Nat ⊕' False := .inl ⟨True.intro, 5⟩
def universeSum : Type ⊕ Type := .inl Nat
theorem precedence : nested = Sum.inr (Sum.inl (true, 3)) := rfl
theorem sortPair : sorts = PSum.inl (PProd.mk True.intro 5) := rfl
""")
    run(checker, "build", "--oracle", "-I", lib, "-o", out, sums)
    for f in files + [examples / "Inductive.lean", examples / "Equations.lean"]:
        run(checker, "build", "--no-axioms", "--oracle", "-j", "4", "-o", out, f)
    client = root / "Client.lean"
    client.write_text(f"""import Main
import Wide
import Sections
import Relocation
open Series
#check Relocation.relocateOnce
example : (Sections.wrap (A := Nat) (x := 1)).value = 1 := rfl
#synth Weight Sample
example : combined 5 = 50 := rfl
example : score ({{ index := 7, value := 4 }} : Sample) = 11 := rfl
example (s : Sample) : s.value = Sample.value s := rfl
example : explicitId (α := Nat) item191 = 191 := rfl
example : huge = {huge} := rfl
example : limit = 9223372036854775807 := rfl
example : textα = "🌙✓λ" := rfl
""")
    run("lean", client, env=env)
    client.write_text("""import Inductive
import Lean
open Lean
run_meta do
  let env ← getEnv
  let .regular 7 2 4 := getNoConfusionInfo env `Counted.noConfusion | throwError "bad family arity"
  let .perCtor 7 2 := getNoConfusionInfo env `Counted.more.noConfusion | throwError "bad continuation"
  unless isSparseCasesOn env `Counted.more.elim do throwError "not sparse"
  unless isAuxRecursor env `Counted.ctorElim do throwError "not auxiliary"
  unless Elab.Term.elabAsElim.hasTag env `Counted.more.elim do throwError "not elim"
  unless isProtected env `Counted.noConfusionType do throwError "unprotected"
example (x y : Peano) (h : Peano.next x = Peano.next y) : x = y := by
  injection h with e
example (n : Nat) (x y : Counted n) (h : Counted.more n x = Counted.more n y) : x = y := by
  injection h with _ e
example (x : OddSteps) (h : EvenSteps.more x = EvenSteps.zero) : False := by
  injection h
example (x y : Nested) (h : Nested.wrap (.some x) = Nested.wrap (.some y)) : x = y := by
  injection h with e
  injection e with w
""")
    run("lean", client, env=env)
    client.write_text("""import Classes
#synth Scale (List Nat)
example : (2 : Nat) + 3 = 6 := rfl
example : timesThree [1,2,3] = [3,6,9] := rfl
example : ( { value := 1, count := 2 } : Tagged Nat ).count = 2 := rfl
""")
    run("lean", client, env=env)
    # The stock compiler produces an independent reference for the
    # same indexed, mutual, nested, proof-bearing and enum constructors.
    sample = source / "Families.lean"
    sample.write_text("module\n@[expose] public section\n" +
                      (examples / "Inductive.lean").read_text() + """
inductive Marker where | mk
inductive Seal (α : Type u) where | mk (a : α) (h : a = a)
inductive Token : Nat → Type where
  | unit (x : Nat) : Token 0
  | left (n : Nat) : Token (Nat.succ n)
  | right (n : Nat) : Token (Nat.succ n)
inductive Message (α : Type u) where
  | nil
  | one (x : α)
  | pair (x y : α)

inductive Mixed (α : Type u) (β : Type v) where
  | first (x : α)
  | second (y : β)
  | both (x : α) (y : β)

inductive Pack (α : Type u) (β : α → Type v) where
  | mk (x : α) (y : β x)

inductive VecA (α : Type u) : Nat → Type u where
  | nil : VecA α 0
  | cons (n : Nat) (x : α) (t : VecA α n) : VecA α (Nat.succ n)

inductive Checked (p : Prop) where
  | make (proof : p) (n : Nat)

theorem extra {p : Prop} (a b : Nat) (u v : p)
    (h : Checked.make u a = Checked.make v b) : a = b := by
  injection h
""")
    ref = root / "reference.olean"
    run("lean", "-R", source, "-o", ref, sample)
    run(checker, "build", "--oracle", "--no-axioms", "-R", source, "-o", out, sample)
    names = []
    for family, ctors, data in [
        ("Peano", "zero next", "next"), ("Boxed", "box", "box"),
        ("Counted", "empty more", "more"), ("InfTree", "tip branch", "branch"),
        ("EvenSteps", "zero more", "more"), ("OddSteps", "more", "more"),
        ("Container", "none some", "some"), ("Nested", "wrap", "wrap"),
        ("Marker", "mk", ""), ("Seal", "mk", "mk"),
        ("Token", "unit left right", "unit left right"),
        ("Message", "nil one pair", "one pair"),
        ("Mixed", "first second both", "first second both"),
        ("Pack", "mk", "mk"), ("VecA", "nil cons", "cons"),
        ("Checked", "make", "make"),
    ]:
        names.extend(family + "." + s for s in ("ctorIdx", "noConfusionType", "noConfusion"))
        if len(ctors.split()) > 1:
            names.extend([family + ".ctorElimType", family + ".ctorElim"])
            names.extend(f"{family}.{ctor}.elim" for ctor in ctors.split())
        names.extend(f"{family}.{ctor}.noConfusion" for ctor in data.split())
    assert len(names) == 107
    run("lean", "--run", "Stock.lean", out / "Families.olean", ref, "--bodies", *names)
    # Compile the library in each direction and use its exported pattern
    # tags in a separate client. A private tag must stay private.
    tagged = source / "Tagged.lean"
    tagged.write_text("module\npublic import Init\n@[match_pattern] private def hidden : Nat := 3\n"
                      "@[expose] public section\n" + Path("../proofs/MatchPatterns.lean").read_text())
    run(checker, "build", "--oracle", "--no-axioms", "-R", source, "-o", out, tagged)
    client.write_text("""import Tagged
def pickTagged (x : Option (List Nat)) : Nat :=
  match x with
  | Tagged.wrapped n => n
  | _ => 0
theorem pickTagged_ok : pickTagged (some [42]) = 42 := rfl
""")
    run("lean", client, env=env)
    run("lean", "-R", source, "-o", root / "Tagged.olean", tagged)
    compare, = comparators
    run(compare, "--names", out / "Tagged.olean", root / "Tagged.olean")
    run(checker, "native", "--oracle", "-I", root, "-I", lib, client)
    tagged.write_text("module\npublic import Init\n@[match_pattern] public def hidden : Nat := 3\n")
    run(checker, "native", tagged, error="match_pattern requires an exposed definition")

    # Compare the inferred domains, binder kinds and dictionary terms.
    # Addition and reversed order use different, convertible constants.
    quantified = source / "Quantified.lean"
    quantified.write_text("module\npublic import Init\n@[expose] public section\n" +
                          Path("../proofs/Quantifiers.lean").read_text())
    reference = root / "Quantified.olean"
    run("lean", "-R", source, "-o", reference, quantified)
    run(checker, "build", "--oracle", "--no-axioms", "-R", source, "-o", out, quantified)
    signatures = "universal existential grouped dependent alternating pair anyMember eachMember " \
                 "notMember unequal useIt provide unnamed globalPredicate left shadow"
    run("lean", "--run", "Stock.lean", out / "Quantified.olean", reference,
        "--convert", "Quantified", "Quantified.bounded", "Quantified.flipped", "--signatures",
        *("Quantified." + name for name in signatures.split()),
        "FamiliesQ.select_correct", "FamiliesQ.section_correct", "FamiliesQ.listTest",
        "--bodies", "FamiliesQ.pick", "FamiliesQ.select", "FamiliesQ.fromSection",
        "FamiliesQ.useFamily", "FamiliesQ.listChoice", env=dict(os.environ, LEAN_PATH=str(root)))

    # A successful first lookup must not mask a later mismatch in
    # either the public interface or the private definition index.
    mismatch = source / "Mismatch.lean"
    header = "module\npublic section\ndef same : Nat := 0\n"
    mismatch.write_text(header + "def changed : Nat := 1\ndef flag : Bool := true\n")
    original = root / "Mismatch.olean"
    run("lean", "-R", source, "-o", original, mismatch)
    mismatch.write_text(header + "def changed : Nat := 2\ndef flag : Nat := 0\n")
    run(checker, "build", "--oracle", "-R", source, "-o", out, mismatch)
    compare = ["lean", "--run", "Stock.lean", out / "Mismatch.olean", original]
    run(*compare, "same", "flag", error="differs from")
    run(*compare, "--bodies", "same", "changed", error="body differs for changed")

    # Query the dependency closure of the actual generated declarations.
    # The pinned Lean elaborator can choose different proof terms.
    client.write_text("""import BooleanEquality
#print axioms BooleanEquality.correct
#print axioms BooleanEquality.equalRecords
#print axioms BooleanEquality.equalWords
#print axioms BooleanEquality.instLawfulBEqTree
example {α : Type u} {β : Type v} [BEq α] [BEq β] [LawfulBEq α] [LawfulBEq β]
    (x y : BooleanEquality.Tree α β) : (x == y) = true ↔ x = y := BooleanEquality.correct x y
""")
    audit = run("lean", client, env=env)
    for name in ["correct", "equalRecords", "equalWords", "instLawfulBEqTree"]:
        assert f"'BooleanEquality.{name}' does not depend on any axioms" in audit, audit
    old = snapshot(out)
    entry.write_text("def List.mergeSort : Nat := 1\n")
    run(checker, "build", "--oracle", "-o", out, entry, error="standard Lean rejected")
    assert snapshot(out) == old
    # Build a binary library, use its registrations in another native project,
    # then read the resulting application back through both kernels.
    library, app = root / "library", root / "app"
    run(checker, "build", "--oracle", "-I", lib, "-o", library, examples / "Mixed/Library/Alternate.lean")
    run(checker, "build", "-I", library, "-I", lib, "-o", app, examples / "Mixed/App/Main.lean")
    assert run(checker, "eval", "-I", library, "-I", lib, app / "Main.olean", "result", "5") == "8"
    env["LEAN_PATH"] = os.pathsep.join(map(str, [app, library]))
    run("lean", "--run", "../bridge/Replay.lean", "Client", "Main", env=env)
    client.write_text("prelude\nimport Main\nexample : Eq (result 5) 8 := Eq.refl 8\n")
    run("lean", client, env=env)


with tempfile.TemporaryDirectory() as tmp:
    test(Path(tmp))
