"""Run under 'lake env' from a Mathlib checkout matching lean-toolchain."""
import os
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory


def check(args, accepted, *, source=None):
    result = run(args, input=source, capture_output=True, text=True)
    if (result.returncode == 0) != accepted or result.returncode < 0:
        raise AssertionError(f"{args} returned {result.returncode}\n{result.stdout}{result.stderr}")


checker, comparer = (Path(arg).resolve() for arg in sys.argv[1:])
includes = [arg for path in os.environ['LEAN_PATH'].split(os.pathsep)
            if path for arg in ('-I', str(Path(path).resolve()))]
tests = [
    ('theorem one (n : Nat) : ∃ m : Nat, m = n := by use n', True),
    ('theorem two (n : Nat) : ∃ m k : Nat, m = k := by use n, n', True),
    ('theorem localProof (p : Prop) (h : p) : ∃ _ : Nat, p := by use 0', True),
    ('theorem next (p : Nat → Prop) (h : ∀ x, p x) : ∃ x, p x := by\n'
     '  use 1\n  exact h 1', True),
    ('theorem custom (p : Nat → Prop) (h : ∀ x, p x) : ∃ x, p x := by '
     'use (discharger := exact h 2) 2', True),
    ('theorem skipCustom : ∃ x : Nat, x = 2 := by\n'
     '  use (discharger := skip) 2\n  rfl', True),
    ('def keepDataGoal : Nat × Bool := by\n'
     '  use (discharger := assumption) 2\n  exact true', True),
    ('theorem wrongCustom : ∃ x : Nat, x = 2 := by '
     'use (discharger := assumption) 2', False),
    ('theorem wrong : ∃ m : Nat, m = 0 := by use 1', False),
]
with TemporaryDirectory() as directory:
    root = Path(directory)
    source = root / 'Witness.lean'
    stock, native = root / 'stock', root / 'native'
    stock.mkdir()
    native.mkdir()
    cases = [('\n'.join(text for text, expected in tests if expected), True)]
    cases.extend((text, False) for text, expected in tests if not expected)
    for body, accepted in cases:
        source.write_text('import Mathlib.Tactic.Use\n' + body + '\n')
        check(['lean', '-R', root, '-o', stock / 'Witness.olean', source], accepted)
        print(f'Lean accepted={accepted}', flush=True)
        for jobs in (1, 8):
            check([checker, 'build', '--oracle', '-j', str(jobs), *includes,
                   '-o', native, source], accepted)
            if accepted:
                check([comparer, str(jobs), stock, native, "--theorem-statements"], True, source='Witness\n')
            print(f'LeanOx accepted={accepted} at {jobs} domains', flush=True)
print('Native Mathlib use agrees with Lean on witness fixtures')

with TemporaryDirectory() as directory:
    root = Path(directory)
    wrapper, client = root / 'Wrapper.lean', root / 'Client.lean'
    output = root / 'out'
    client.write_text('module\nimport Wrapper\npublic theorem witness : ∃ n : Nat, n = 0 := by use 0\n')
    for public in (True, False):
        prefix = 'public ' if public else ''
        wrapper.write_text(f'module\n{prefix}import Mathlib.Tactic.Use\n')
        check(['lean', '-R', root, '-o', root / 'Wrapper.olean', wrapper], True)
        old_path = os.environ['LEAN_PATH']
        os.environ['LEAN_PATH'] = str(root) + os.pathsep + old_path
        try:
            check(['lean', '-R', root, client], public)
        finally:
            os.environ['LEAN_PATH'] = old_path
        check([checker, 'build', '--oracle', '-j', '8', *includes,
               '-R', root, '-o', output, client], public)
        print(f'Public forwarding import={public} exposed use={public}', flush=True)
