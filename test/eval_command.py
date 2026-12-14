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
