"""The generated module check must locate differences even if both files compile."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import shutil
import sys


def build(root, name, source):
    file = root / (name + '.lean')
    # Stock Lean can emit both orders of independent axioms in
    # the same map order. LeanOx's native writer preserves source order.
    if name == 'Order':
        file.write_text(source.replace('public ', '') + '\n')
        run([sys.argv[2], 'build', '-o', root, file], capture_output=True, check=True)
        return
    header = '' if name == 'Embedded' else 'module\n'
    file.write_text(header + source + '\n')
    result = run(['lean', '-o', file.with_suffix('.olean'), file], cwd=root,
                 text=True, capture_output=True)
    assert result.returncode == 0, result.stdout + result.stderr


def compare(jobs, names, *flags):
    return run([sys.argv[1], str(jobs), left, right, *flags], input=''.join(m + '\n' for m in names),
               text=True, capture_output=True)


with TemporaryDirectory() as tmp:
    root = Path(tmp)
    shutil.copy(Path(__file__).resolve().parents[1] / 'lean-toolchain', root)
    left, right = root / 'reference', root / 'candidate'
    left.mkdir()
    right.mkdir()
    a, b = 'public axiom A : Nat', 'public axiom B : Nat'
    cases = {
        'Body': ('public def f := 2', 'public def f := 3', 'f differs in body'),
        'PrivateBody': ('def f := 2', 'def f := 3', 'full view'),
        'Types': (a, 'public axiom A : Bool', 'A differs in type'),
        'Order': (a + '\n' + b, b + '\n' + a, 'declaration 1 is A vs B'),
        'Keys': (a, b, 'only in reference [A], only in candidate [B]'),
    }
    for name, (source, changed, _) in cases.items():
        build(left, name, source)
        build(right, name, changed)
    build(left, 'Proof', "public axiom h : True\npublic theorem t : True := h")
    build(right, 'Proof', "public axiom h : True\npublic theorem t : True := True.intro")
    assert compare(1, ['Proof']).returncode == 1
    assert compare(1, ['Proof', 'Order'], '--theorem-statements').returncode == 0
    assert compare(1, ['Types'], '--theorem-statements').returncode == 1
    build(left, 'Agree', a)
    build(right, 'Agree', a)
    for jobs in (1, 8):
        good = compare(jobs, ['Agree'])
        assert good.returncode == 0, good.stderr
        # Ordinary and meta Init are both implicit, even when Init is external.
        planned = compare(jobs, ['Agree\tInit\tInit'], '--imports')
        assert planned.returncode == 0, planned.stderr
        missing = compare(jobs, ['Agree\tInit'], '--imports')
        assert missing.returncode == 1 and 'scheduled imports' in missing.stderr, missing
        bad = compare(jobs, cases)
        assert bad.returncode == 1, bad
        lines = bad.stderr.splitlines()
        assert len(lines) == len(cases), lines
        for line, (name, (_, _, expected)) in zip(lines, cases.items()):
            assert line.startswith(name + ': ') and expected in line, (expected, line)

    # Keep every logical declaration identical while changing only the IR.
    for suffix in ['.olean', '.olean.private', '.olean.server']:
        shutil.copy(left / ('Body' + suffix), right)
    for jobs in (1, 8):
        assert compare(jobs, ['Body']).returncode == 0
        bad = compare(jobs, ['Body'], '--ir')
        assert bad.returncode == 1 and 'different IR for' in bad.stderr, bad
    for suffix in ['.ir', '.ir.sig']:
        shutil.copy(left / ('Body' + suffix), right)
    assert compare(8, ['Body'], '--ir').returncode == 0
    (right / 'Body.ir').unlink()
    assert compare(8, ['Body'], '--ir').returncode != 0

    for directory, number in [(left, 2), (right, 3)]:
        build(directory, 'Embedded', f'def f := {number}')
    bad = compare(8, ['Embedded'], '--ir')
    assert bad.returncode == 1 and 'different IR for' in bad.stderr, bad
    shutil.copy(left / 'Embedded.olean', right)
    assert compare(8, ['Embedded'], '--ir').returncode == 0
