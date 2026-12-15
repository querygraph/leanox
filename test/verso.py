"""Check inline documentation without relying on installed Lean in runtest."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys

valid = '''section
set_option doc.verso true
def earlier := 10
/-- {lean (type := "Nat")}`earlier + 1` and {lean}`1 : Nat`. -/
def documented := earlier
/-- {lean}`n.succ` and {lean}`withParameter n`. -/
def withParameter (n : Nat) := n
/-- {lean}`f x : α`. -/
def dependent {α : Type} (f : α → α) (x : α) : α := f x
end
/-- {lean}`notInScope` -/
def noVerso := 1
'''
with TemporaryDirectory() as tmp:
    path = Path(tmp) / 'Roles.lean'

    def check(text, location=None):
        path.write_bytes(text.encode())
        for jobs in ('1', '4'):
            result = run([sys.argv[1], 'native', '-j', jobs, path],
                         capture_output=True, text=True, timeout=30)
            assert result.returncode == (2 if location else 0), result.stderr
            if location:
                assert location + ' inline Lean:' in result.stderr, result.stderr
        if '--oracle' in sys.argv:
            result = run(['lean', path], capture_output=True, text=True, timeout=30)
            assert (result.returncode != 0) == bool(location), result.stdout
            if location:
                assert location in result.stdout, result.stdout

    check(valid)
    check('set_option doc.verso true\n/-- {lean}`w.succ` -/\n'
          'def bodyOnly : Nat → Nat := fun w => w\n', ':2:11:')
    for newline in ('\n', '\r\n'):
        for code, offender in [('Nat.succ "x"', '"x"'), ('unknownItem', 'unknownItem')]:
            line = 'αβ {lean}`Nat.zero` then {lean}`' + code + '`. -/'
            source = newline.join(['set_option doc.verso true', '/-- A role', line,
                                   'def exampleValue := 1', ''])
            check(source, f':3:{line.index(offender)}:')
