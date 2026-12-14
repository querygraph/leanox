"""Cross-file isolation and recovery after a failed elaboration."""
import json
from pathlib import Path
from subprocess import check_output, run
import sys
from tempfile import TemporaryDirectory

probe, checker = sys.argv[1:]
lib = Path(check_output(['lean', '--print-prefix'], text=True).strip()) / 'lib/lean'
with TemporaryDirectory() as tmp:
    files = []
    for i, body in enumerate([
        'def localNumber : Nat := Nat.zero',
        'def result : Nat := localNumber',
        'def localNumber : Nat := Nat.succ Nat.zero',
        'def another : Nat := Nat.zero',
    ]):
        path = Path(tmp) / f'Case{i}.lean'
        header = 'prelude\nimport Init.Prelude\n' if i < 3 else ''
        path.write_text(header + body + '\n')
        files.append(path)
    args = ['-I', lib, '-j', '2']
    rows = [json.loads(line) for line in
            check_output([probe, *args, *files], text=True).splitlines()]
    assert [row['file'] for row in rows] == list(map(str, files))
    assert [row['reused_imports'] for row in rows] == [False, True, True, False]
    assert 'unknown constant localNumber' in rows[1]['first_line']
    for path, row in zip(files, rows):
        cold = run([checker, 'native', *args, path], capture_output=True, text=True)
        assert cold.returncode in (0, 2), cold.stderr
        assert row['status'] == ('native_accepted' if not cold.returncode else 'diagnostic')
        if cold.returncode:
            assert row['first_line'] in cold.stderr
