"""Cross-check Lean 4.36 source and binary module boundaries."""
from pathlib import Path
import os
import subprocess
import sys
import tempfile

checker, mode = sys.argv[1:]


def run(*args, path=None, reject=False):
    env = dict(os.environ, LEAN_PATH="" if path is None else str(path))
    p = subprocess.run(args, env=env, capture_output=True, text=True, timeout=120)
    if p.returncode < 0 or (p.returncode != 0) != reject:
        raise RuntimeError(f"{args}: {p.returncode}\n{p.stdout}{p.stderr}")
    return p.stdout.strip()


def snapshot(out):
    return {f.name: f.read_bytes() for f in out.iterdir()}


def test(root):
    source = Path("../examples/Visibility")
    entry = source / "Inspect.lean"
    proof = Path("../proofs/Visibility.lean")
    out, src = root / "lib", root / "src"
    src.mkdir()
    client = root / "Use.lean"
    flags = ["--no-axioms"]
    if mode == "oracle":
        flags += ["--oracle"]
    for jobs in (["8"] if mode == "oracle" else ["1", "8"]):
        build = [checker, "build", *flags, "-j", jobs, "-o", out]
        run(*build, "--ir", "Inspect.plusOne", "--ir", "Library.total", "--ir", "Numbers.answer", entry)
        run(*build, "--ir", "Visibility.visibility", proof)
        if jobs == "1":
            serial = snapshot(out)
        elif mode == "native":
            assert len(serial) == 25 and serial == snapshot(out)

    # No prelude is needed to test access upgrades on binary imports.
    name = src / "Toggle.lean"
    name.write_text("""module
prelude
public inductive Switch where
  | off
  | on
def internalValue := Switch.off
public def value := Switch.on
namespace Signal
public protected def active := Switch.on
public def quiet := Switch.off
private def secret := Switch.on
end Signal
namespace Facade
export Signal (quiet active secret)
end Facade
public def sealedChoice (a : Switch) := aux a where aux (x : Switch) := x
@[expose] public def openChoice (a : Switch) := aux a where aux (x : Switch) := x
""")
    if mode == "oracle":
        run(*build, name)
        client.write_text("module\nprelude\nimport all Toggle\nprivate def x := internalValue\n")
        result = run("lean", client, path=out, reject=True)
        assert "noncomputable" in result and "PANIC" not in result, result
    run(*build, "--ir", "_private.Toggle.0.internalValue", name)
    libraries = [out]
    if mode == "oracle":
        std = root / "std"
        std.mkdir()
        run("lean", "-R", src, "-o", std / "Toggle.olean", name)
        libraries.append(std)
    for library in libraries:
        for directive, reject in [("public import Toggle", True),
                                  ("public import Toggle\nimport all Toggle", False),
                                  ("import all Toggle", False)]:
            client.write_text(f"module\nprelude\n{directive}\nprivate def x := internalValue\n")
            run(checker, "native", "--no-axioms", "-I", library, client, reject=reject)
            if mode == "oracle":
                run("lean", client, path=library, reject=reject)

        for directive, body, reject in [
            ("import Toggle", "open Switch\nprivate noncomputable def x := @recOn", True),
            ("import Toggle", "open Signal\nprivate noncomputable def x := active", True),
            ("import Toggle", "open Signal (active)\nprivate noncomputable def x := active", False),
            ("import Toggle", "open Facade\nprivate noncomputable def x := quiet", False),
            ("import Toggle", "open Facade\nprivate noncomputable def x := active", True),
            ("import Toggle", "private noncomputable def x := Facade.active", False),
            ("import Toggle", "open Facade renaming active → up in\nprivate noncomputable def x := up", False),
            ("import Toggle", "private noncomputable def x := Facade.secret", True),
            ("import all Toggle", "private noncomputable def x := Facade.secret", False),
        ]:
            client.write_text(f"module\nprelude\n{directive}\n{body}\n")
            run(checker, "native", "--no-axioms", "-I", library, client, reject=reject)
            if mode == "oracle":
                run("lean", client, path=library, reject=reject)

        for directive, fn, reject in [
            ("import Toggle", "sealedChoice.aux", True),
            ("import all Toggle", "sealedChoice.aux", False),
            ("import Toggle", "openChoice.aux", False),
        ]:
            client.write_text(f"module\nprelude\n{directive}\nprivate noncomputable def x := {fn} Switch.on\n")
            run(checker, "native", "--no-axioms", "-I", library, client, reject=reject)
            if mode == "oracle":
                run("lean", client, path=library, reject=reject)

    # A private import may supply a hidden implementation, but cannot
    # occur in a visible type, a re-export or an exposed body.
    probe = src / "Probe.lean"
    for f in source.glob("*.lean"):
        (src / f.name).write_bytes(f.read_bytes())
    cases = [
        ("import Numbers\npublic def copy := Numbers.answer", False),
        ("import Numbers\n@[expose] public def copy := Numbers.answer", True),
        ("import Numbers\npublic theorem copy : Numbers.twice 6 = 12 := Numbers.sample", True),
        ("public import Numbers\nprivate theorem bad : Numbers.answer = 12 := rfl", True),
        ("import Library\nprivate def bad := Offset.delta", True),
        ("public import all Numbers", True),
        ("private def hidden := 5\n@[expose] public def key := ``hidden\n"
         "public theorem nameKey : key = Lean.Name.str (Lean.Name.num `_private.Probe 0) \"hidden\" := rfl", False),
        ("private def x := 1\npublic def x := 2", True),
        ("import all Numbers\nprivate theorem ok : Numbers.answer = 12 := rfl", False),
        ("set_option autoImplicit false\npublic def bad (x : α) := x", True),
        ("private def hidden := 5\npublic theorem bad : hidden = 5 := rfl", True),
    ]
    for text, reject in cases:
        probe.write_text("module\n" + text + "\n")
        run(checker, "native", "--no-axioms", probe, reject=reject)
        if mode == "oracle":
            run("lean", "-R", src, probe, path=out, reject=reject)
    before = snapshot(out)
    (out / "Inspect.ir.sig").unlink()
    run(*build, entry, reject=True)
    assert snapshot(out) == {k: v for k, v in before.items() if k != "Inspect.ir.sig"}
    (out / "Inspect.ir.sig").write_bytes(before["Inspect.ir.sig"])
    if mode == "native":
        return

    # The private family can always use PUnit from the private view.
    # Public families generate casesOn only when PUnit is exported.
    lib = Path(run("lean", "--print-prefix")) / "lib" / "lean"
    for visibility in ("", "public "):
        for family in ("Seal", "Internal"):
            reject = not visibility and family == "Seal"
            probe.write_text(f"""module
prelude
{visibility}import Init.Prelude
public inductive Seal where | mk
private inductive Internal where | mk
private noncomputable def probe := @{family}.casesOn.{{1}}
""")
            run(checker, "native", "-I", lib, probe, reject=reject)
            run("lean", probe, reject=reject)

    client.write_text("""module
public import Inspect
public meta import Inspect
public import Visibility
public meta import Visibility
example : Inspect.plusOne 6 = 13 := rfl
example : Library.keep [true] = Library.keep [true] := rfl
example : Library.echo 7 = Library.echo 7 := rfl
#eval Inspect.plusOne 6
#eval Library.total 9
#eval Numbers.answer
#eval Visibility.visibility true [(false,true),(false,false)]
#eval Visibility.visibility false [(false,true),(true,true)]
#print axioms Library.sample
#print axioms Visibility.signatureNeverFull
""")
    lines = run("lean", client, path=out).splitlines()
    assert lines[:5] == ["13", "21", "12", "1", "0"], lines
    assert len(lines) == 7 and all("does not depend on any axioms" in x for x in lines[5:])
    client.write_text("import Inspect\nexample : Numbers.answer = 12 := rfl\n#eval Library.total 9\n")
    assert run("lean", client, path=out) == "21"
    # Check dependent defaults through both writers and readers. The
    # constructor order differs from the order required by upper.
    lib = Path(run("lean", "--print-prefix")) / "lib/lean"
    example = src / "RangeDefaults.lean"
    example.write_text("""module
prelude
public import Init.Core
public section
structure RangeDefaults (α : Type u) where
  lower : Nat := 4
  upper : Nat := Nat.add lower spacing
  spacing : Nat := 3
  payload : List α := List.nil
deriving Inhabited

class ConvertTo (α : Type u) (β : outParam (Type v)) where
  convert : α → β
class RankOf (α : Type u) where
  rank : α → Nat
instance convertFlag : ConvertTo Bool Nat where
  convert _ := 42
instance rankNumber : RankOf Nat where
  rank n := n
instance rankConverted {α : Type u} {β : Type v} [RankOf β] [ConvertTo α β] : RankOf α where
  rank x := RankOf.rank (ConvertTo.convert x)

@[expose] def plusStep (x : Nat) (step := 2) (stop : Nat := Nat.add x step) := stop

section
variable {α : Type} (item : α)
@[expose] def chooseItem (other : α := item) := other
end
""")
    client.write_text("""module
prelude
public import RangeDefaults
private theorem output : RankOf.rank true = 42 := rfl
private theorem args : plusStep (step := 3) 7 = 10 := rfl
private theorem sectionNames : chooseItem (α := Nat) (item := 6) = 6 := rfl
private theorem constructorNames :
    (RangeDefaults.mk (payload := List.nil) (α := Nat) 1 2 3).upper = 2 := rfl
private theorem fresh : ({} : RangeDefaults Nat).upper = 7 := rfl
private theorem override : ({ lower := 11, spacing := 2 : RangeDefaults Nat }).upper = 13 := rfl
private theorem initialized : (default : RangeDefaults Nat).upper = 7 := rfl
""")
    run("lean", "-R", src, "-o", std / "RangeDefaults.olean", example)
    run(checker, "build", "--oracle", "-I", lib, "-o", out, example)
    for library in [std, out]:
        run("lean", client, path=library)
        run(checker, "native", "--oracle", "-I", library, "-I", lib, client)
    # Imported parents include a transitive field and a second direct
    # subobject. Check inherited projections in a new Leanox client.
    inherited = src / "Inherited.lean"
    inherited.write_text("""module
prelude
public import Init.Core
public section
structure ParentOne where
  value : Nat
structure ParentTwo where
  stamp : Nat
structure Child extends ParentOne where
  extra : Nat
structure Combined extends Child, ParentTwo where
  last : Nat
""")
    run("lean", "-R", src, "-o", std / "Inherited.olean", inherited)
    client.write_text("""module
prelude
import Inherited
private theorem deep (c : Combined) : c.value = c.toChild.toParentOne.value := rfl
private theorem other (c : Combined) : c.stamp = c.toParentTwo.stamp := rfl
""")
    run("lean", client, path=std)
    run(checker, "native", "--oracle", "-I", std, "-I", lib, client)
    # A coercion in the continuation prevents identity-bind elimination.
    client.write_text("""module
prelude
import Init.Data.Option.Basic
import Init.Data.Option.Coe
private def nested (act : Option Nat) : Option (Option Nat) := do
  let x ← act
  return x
private theorem inserted : nested (some 2) = some (some 2) := rfl
""")
    run("lean", client)
    run(checker, "native", "--oracle", "-I", lib, client)
    # import all can use a private safe definition alongside partial
    # runtime code. An explicit request for the partial worker fails.
    example = src / "Restricted.lean"
    example.write_text("""module
prelude
public import Init.Core
private partial def spin (x : Nat) : Nat := spin x
private def checked (x : Nat) := x
""")
    run("lean", "-R", src, "-o", std / "Restricted.olean", example)
    client.write_text("""module
prelude
import all Restricted
private theorem good (x : Nat) : checked x = x := rfl
""")
    run("lean", client, path=std)
    run(checker, "native", "--oracle", "-I", std, "-I", lib, client)
    run(checker, "check", "-I", lib, std / "Restricted.olean",
        "_private.Restricted.0.spin._unsafe_rec", reject=True)
    # An exposed data definition uses a private theorem to construct
    # a proof field. A public client can compute with the data alone.
    example = src / "Certified.lean"
    example.write_text("""module
public structure Certified where
  x : Nat
  ok : x = x
private theorem hiddenWitness (n : Nat) : n = n := rfl
@[expose] public def certify (n : Nat) : Certified :=
  ⟨n, by exact hiddenWitness n⟩
""")
    run("lean", "-R", src, example)
    run(*build, example)
    client.write_text("""module
public import Certified
example (n : Nat) : (certify n).x = n := rfl
#print axioms certify
""")
    assert "does not depend on any axioms" in run("lean", client, path=out)
    client.write_text("module\npublic import Certified\n#check hiddenWitness\n")
    assert "hiddenWitness" in run("lean", client, path=out, reject=True)
    # Hidden axiom dependencies must still be reported.
    name.write_text("""module
namespace Trusted
axiom assumptionA : False
public theorem claim : False := assumptionA
end Trusted
""")
    run(checker, "build", "--oracle", "-o", out, name)
    client.write_text("module\npublic import Toggle\n#print axioms Trusted.claim\n")
    assert "[_private.Toggle.0.Trusted.assumptionA]" in run("lean", client, path=out)
    print("Lean module visibility, meta execution and axiom dependencies agree")


with tempfile.TemporaryDirectory() as directory:
    test(Path(directory))
