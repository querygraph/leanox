"""Native #eval is ordered, checked and separate from declaration output."""
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

checker = str(Path(sys.argv[1]).resolve())
source = r'''def double (n : Nat) := n+n
def large (x : Nat) : Bool := match x with
  | 0 => false
  | 18446744073709551616 => true
  | _ => false
#eval double 21
#eval show Nat from 2+3
#eval large (2 ^ 64)
#eval large (2 ^ 64 + 1)
#eval (0xFF, 0b11, 0o17)
#eval ("hé🙂", true, 3)
#eval #[1,2,3]
#eval [some 1, none]
#eval some (some 2)
#eval (-3 : Int)
#eval 15#8
#eval 2 ^ 255
def after := double 2
#eval after
'''
expected = '''42
5
true
false
(255, 3, 15)
("hé🙂", true, 3)
#[1, 2, 3]
[some 1, none]
some (some 2)
-3
0x0f#8
57896044618658097711785492504343953926634992332820282019728792003956564819968
4
'''
with TemporaryDirectory() as tmp:
    path = Path(tmp) / 'Evaluation.lean'
    path.write_text(source)
    if '--oracle' in sys.argv:
        assert run(['lean', path], text=True, capture_output=True, check=True).stdout == expected

    def invoke(*args):
        return run([checker, *args, path], text=True, capture_output=True, timeout=30)

    for jobs in ('1', '4'):
        result = invoke('native', '-j', jobs, '--no-axioms')
        assert result.returncode == 0, result.stderr
        assert result.stdout == expected, result.stdout
    result = invoke('export')
    assert result.returncode == 0 and '$eval' not in result.stdout, result.stderr
    assert result.stdout.startswith('{')
    for bad in ('#eval show Nat from false', '#eval missing', '#eval true + 1', '#eval Nat.succ',
                '#eval', '#eval later\ndef later := 1'):
        path.write_text('#eval 1\n' + bad + '\n')
        result = invoke('native')
        assert result.returncode != 0 and not result.stdout, (bad, result)

    # Examples share the temporary declaration path, but can be open
    # over section variables and have no output or exported declarations.
    path.write_text('')
    empty = invoke('export')
    assert empty.returncode == 0, empty.stderr
    path.write_text('''example : True := by trivial
example (n : Nat) : n = n := by trivial
example (p : Prop) (hp : p) : p ∧ True := by trivial
example (h : False) : 1 = 2 := by trivial
example : 2 < 3 := by trivial
example (n : Nat) : Nat := n + 1
example := 3
section
variable (x : Nat) (h : False)
example : False := h
example : Nat := x
end
''')
    if '--oracle' in sys.argv:
        run(['lean', path], check=True)
    for jobs in ('1', '4'):
        result = invoke('export', '-j', jobs)
        assert result.returncode == 0, result.stderr
        assert result.stdout == empty.stdout
    for bad in ('1 = 2 := by trivial', 'False := by trivial',
                'Nat := true', '1 = 2 := rfl'):
        path.write_text('example : ' + bad + '\n')
        result = invoke('native')
        assert result.returncode != 0 and 'example:' in result.stderr, result.stderr

    path.write_text('module\nprivate def Hidden := Nat\npublic example : Hidden := (1 : Nat)\n')
    result = invoke('native')
    assert result.returncode != 0 and 'Hidden' in result.stderr, result.stderr
    path.write_text('module\nprivate def Hidden := Nat\npublic example : Type := Hidden\n')
    result = invoke('native')
    assert result.returncode == 0, result.stderr

    if '--oracle' in sys.argv:
        path.write_text('#eval compare 2 3\n#eval compare 3 3\n#eval compare 4 3\n')
        expected = run(['lean', path], text=True, capture_output=True, check=True).stdout
        prelude = Path(tmp) / 'Order.ndjson'
        script = Path(__file__).resolve().parents[1] / 'tools/prelude.sh'
        with prelude.open('wb') as output:
            run(['sh', script, 'Ordering.lt', 'Ordering.eq', 'Ordering.gt',
                 'instOrdNat', 'Ord.compare'], stdout=output, check=True)
        for jobs in ('1', '4'):
            result = invoke('native', '--prelude', prelude, '-j', jobs)
            assert result.returncode == 0, result.stderr
            assert result.stdout == expected, result.stdout

    path.write_text('axiom hidden : Nat\n#eval hidden + 1\n')
    for jobs in ('1', '4'):
        result = invoke('native', '-j', jobs)
        assert result.returncode == 2 and not result.stdout
        assert 'opaque constants or axioms including hidden' in result.stderr

    # Partial definitions are opaque to the kernel. With compiled imports,
    # a stuck evaluation runs calls on first-order data as compiled code.
    if '--oracle' in sys.argv:
        root = Path(__file__).resolve().parents[1]
        package = Path(tmp) / 'package'
        package.mkdir()
        (package / 'lean-toolchain').write_text((root / 'lean-toolchain').read_text())
        (package / 'lakefile.toml').write_text('name = "probe"\n[[lean_lib]]\nname = "Partial"\n')
        (package / 'Partial.lean').write_text('''module
public partial def collatz (n steps : Nat) : Nat :=
  if n ≤ 1 then steps
  else if n % 2 = 0 then collatz (n / 2) (steps + 1) else collatz (3 * n + 1) (steps + 1)
public partial def spin (n : Nat) : Nat := spin (n + 1)
public partial def label (n : Nat) : String := if n = 0 then "" else label (n - 1)
''')
        run(['lake', 'build', 'Partial'], cwd=package, capture_output=True, check=True)
        built = package / '.lake/build/lib/lean'
        installed = run(['lean', '--print-libdir'], text=True, capture_output=True,
                        check=True).stdout.strip()

        def imported(text, jobs='4'):
            path.write_text('import Partial\n' + text)
            return run([checker, 'native', '-j', jobs, '-I', built, '-I', installed, path],
                       text=True, capture_output=True, timeout=600)

        text = ('#eval collatz 27 0\n#eval collatz 1 5\n#eval (collatz 97 0, collatz (10^30) 0)\n'
                '#eval (label 3).length\n#eval label 2 ++ "x"\n')
        path.write_text('import Partial\n' + text)
        expected = run(['lean', path], text=True, capture_output=True, check=True,
                       env={**__import__('os').environ, 'LEAN_PATH': str(built)}).stdout
        assert expected == '111\n5\n(118, 467)\n0\n"x"\n', expected
        for jobs in ('1', '4'):
            result = imported(text, jobs)
            assert result.returncode == 0, result.stderr
            assert result.stdout == expected, result.stdout
        result = imported('#eval spin 0\n')
        assert result.returncode == 2 and not result.stdout
        assert 'IR step budget exhausted' in result.stderr, result.stderr
        # A theorem cannot observe executable code.
        result = imported('theorem ran : collatz 1 5 = 5 := rfl\n')
        assert result.returncode == 1 and 'ran: type mismatch' in result.stdout + result.stderr, result.stderr

        # Library code that the kernel cannot reduce runs as compiled code:
        # a loop behind a classical decision, derived instances kept only as
        # IR, an instance passed as a closure, Format, Repr and ToString results
        # printed by Lean's own compiled printers, constructors with packed
        # scalar fields and names with computed hashes.
        path.write_text('''import Lean
open Lean
#eval compare (JsonRpc.RequestID.num 2) (.num 2)
#eval compare JsonRpc.RequestID.null (.num 2)
#eval (JsonRpc.Request.mk (.num 1) "m" (5 : Nat)) == ⟨.str "1", "m", 5⟩
#eval (Widget.TaggedText.tag 1 (.text "a") : Widget.TaggedText Nat) == .tag 1 (.text "a")
#eval repr (Widget.TaggedText.tag 3 (.append #[.text "x", .text "y"]) : Widget.TaggedText Nat)
#eval toJson (Lsp.MarkupKind.ofNat 1)
#eval repr (Doc.Inline.emph #[.text "a", .code "b"] : Doc.Inline Empty)
#eval compare (Doc.Inline.code "a" : Doc.Inline Nat) (.text "b")
#eval repr ((List.range 40).map fun i => (i, i * 1000))
#eval (Std.Format.fill (Std.Format.joinSep ((List.range 60).map fun i => repr (i*1000)) ("," ++ Std.Format.line)))
#eval repr ((`a.b).append `c)
#eval (Name.mkStr `x "y").hash == (`x.y).hash
#eval repr (some (3 : UInt8), 'c', (7 : UInt64))
''')
        expected = run(['lean', path], text=True, capture_output=True, check=True).stdout
        assert expected.count('\n') > 15 and 'error' not in expected, expected
        result = run([checker, 'native', '-j', '4', '-I', installed, path],
                     text=True, capture_output=True, timeout=600)
        assert result.returncode == 0, result.stderr
        assert result.stdout == expected, result.stdout
