"""Lean's own front end runs on LeanOx and writes modules Lean uses.

Lake builds test/data/front/Front.lean, a function that runs Lean's
front end on a file and writes its .olean. The IR evaluator runs it on
each fixture: the messages must be Lean's, byte for byte, and Lean, importing
the module LeanOx wrote, must print what it prints importing its own."""
from pathlib import Path
from subprocess import run
import os
import shutil
import sys
from tempfile import TemporaryDirectory

runner = str(Path(sys.argv[1]).resolve())
root = Path(__file__).resolve().parent
data = root / 'data/front'
# Each fixture with the modules it imports, which Lean compiles first.
fixtures = [('Basics', []), ('InitUse', ['Inits']), ('Quot', [])]

with TemporaryDirectory() as tmp:
    tmp = Path(tmp)
    package = tmp / 'package'
    package.mkdir()
    (package / 'lean-toolchain').write_text((root.parent / 'lean-toolchain').read_text())
    (package / 'lakefile.toml').write_text('name = "front"\n[[lean_lib]]\nname = "Front"\n')
    shutil.copy(data / 'Front.lean', package / 'Front.lean')
    run(['lake', 'build', 'Front'], cwd=package, capture_output=True, check=True)
    built = package / '.lake/build/lib/lean'
    installed = run(['lean', '--print-libdir'], cwd=package, text=True, capture_output=True,
                    check=True).stdout.strip()

    for name, deps in fixtures:
        ours, theirs = tmp / name / 'ours', tmp / name / 'theirs'
        for d in (ours, theirs):
            d.mkdir(parents=True)
            # The pinned toolchain, for every `lean` run here, LeanOx's included.
            shutil.copy(root.parent / 'lean-toolchain', d / 'lean-toolchain')
            for m in deps + [name]:
                shutil.copy(data / f'{m}.lean', d / f'{m}.lean')
            shutil.copy(data / f'{name}.use.lean', d / 'Use.lean')
            for m in deps:
                run(['lean', '-o', f'{m}.olean', f'{m}.lean'], cwd=d, capture_output=True, check=True,
                    env={**os.environ, 'LEAN_PATH': str(d)})
        expected = run(['lean', '-o', f'{name}.olean', f'{name}.lean'], cwd=theirs,
                       text=True, capture_output=True,
                       env={**os.environ, 'LEAN_PATH': str(theirs)}).stdout
        result = run([runner, '-I', built, '-I', installed, '--init', 'Lean', 'Front.compile', '0'],
                     cwd=ours, text=True, capture_output=True, timeout=900,
                     env={**os.environ, 'LEANOX_FILE': f'{name}.lean', 'LEAN_PATH': str(ours),
                          'LEANOX_OLEAN': f'{name}.olean', 'LEANOX_MODULE': name})
        assert result.returncode == 0, result.stdout + result.stderr
        # The runner prints the function's result (empty) and its timing.
        messages = result.stdout.rsplit('\n', 2)[0] + '\n'
        assert messages == expected, (messages, expected)
        assert all(l.startswith('link ') for l in result.stderr.splitlines()), result.stderr
        used = [run(['lean', 'Use.lean'], cwd=d, text=True, capture_output=True,
                    env={**os.environ, 'LEAN_PATH': str(d)}).stdout for d in (ours, theirs)]
        assert used[0] == used[1], used
        assert used[0].count('\n') > 5, used[0]
