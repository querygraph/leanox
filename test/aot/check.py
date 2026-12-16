"""Compiled calls must spend the same fuel and match the linked IR."""
import re
from pathlib import Path
from subprocess import check_output, run
from sys import argv
from tempfile import TemporaryDirectory

selected, interpreter = (Path(path).resolve() for path in argv[1:])
lib = check_output(['lean', '--print-libdir'], text=True).strip()


def call(binary, directory, fuel):
    return run([binary, '-I', directory, '-I', lib, '--fuel', str(fuel),
                'exampleCall', '20'], capture_output=True, text=True)


for runner in (interpreter, selected):
    short = call(runner, '.', 5)
    assert short.returncode and 'IR step budget exhausted' in short.stdout, short
    exact = call(runner, '.', 6)
    assert exact.returncode == 0 and exact.stdout == '42\n' and '6 steps' in exact.stderr, exact

# The same binary can link either root without importing the other.
for root, entry, expected in [('Sample', 'exampleCall', '42'), ('Separate', 'independent', '22')]:
    p = run([selected, '-I', '.', '-I', lib, '--root', root, entry, '20'],
            text=True, capture_output=True, check=True)
    assert p.stdout.strip() == expected, p

source = Path('Sample.lean').read_text()
# Stay inside the project so elan selects the pinned Lean compiler.
with TemporaryDirectory(dir='.') as tmp:
    calls = Path(tmp, 'calls')
    calls.write_text('chooseCall 0\nchooseCall 20\ncaptureCall 13\n' * 16)
    def batch(binary):
        result = run([binary, '-j', '8', '-I', '.', '-I', lib, '--calls', calls],
                     capture_output=True, text=True, check=True)
        assert result.stdout == '14\n42\n20\n' * 16, result
        return re.search(r'(\d+) steps', result.stderr)[1]

    assert batch(interpreter) == batch(selected)

    def rebuild(old, new):
        Path(tmp, 'Sample.lean').write_text(source.replace(old, new))
        run(['lean', '-o', 'Sample.olean', 'Sample.lean'], cwd=tmp, check=True)
        return call(selected, tmp, 100)

    # The interpreted callee can change independently of the selected functions.
    live = rebuild('n + 1', 'n + 2')
    assert live.returncode == 0 and live.stdout == '44\n', live
    missing = rebuild('def captureCall', 'def renamedCall')
    assert missing.returncode and 'compiled IR mismatch for captureCall' in missing.stderr, missing
    stale = rebuild('n + n', 'n + 3')
    assert stale.returncode and 'compiled IR mismatch for twice' in stale.stderr, stale
    extern = rebuild('@[noinline] public def bump (n : Nat) := n + 1',
                     '@[extern "lean_nat_succ"] public opaque bump : Nat → Nat')
    assert extern.returncode and 'compiled IR mismatch for bump' in extern.stderr, extern

# The runtime may resolve an extern in another executable root. Omitting
# the entire provider is legal, but a call still needs an implementation.
def external(*dirs, provider=True):
    paths = [arg for directory in dirs for arg in ('-I', directory)]
    roots = ['--root', 'Separate'] if provider else []
    return run([selected, *paths, '-I', lib, '--root', 'Sample', *roots, 'externalCall', '20'],
               text=True, capture_output=True)


absent = external('.', provider=False)
assert absent.returncode and 'missing runtime function optionalTarget' in absent.stdout, absent
present = external('.')
assert present.returncode == 0 and present.stdout == '25\n', present
with TemporaryDirectory(dir='.') as tmp:
    provider = Path('Separate.lean').read_text()
    for changed in [provider.replace('@[export leanox_optional_export]', ''),
                    provider.replace('def provide', 'def redirected')]:
        Path(tmp, 'Separate.lean').write_text(changed)
        run(['lean', '-o', 'Separate.olean', 'Separate.lean'], cwd=tmp, check=True)
        stale = external(tmp, '.')
        assert stale.returncode and 'compiled IR mismatch for optionalTarget' in stale.stderr, stale
