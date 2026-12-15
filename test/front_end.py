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
# Each fixture module with the modules it imports, which Lean compiles
# first. A fixture's source is in data/front, or Lean's own when the
# toolchain has it (Init.Prelude); its client is data/front/NAME.use.lean.
fixtures = [('Basics', []), ('InitUse', ['Inits']), ('Quot', []),
            ('Queries', []), ('Sat', []), ('Init.Prelude', [])]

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
    prefix = Path(run(['lean', '--print-prefix'], cwd=package, text=True, capture_output=True,
                      check=True).stdout.strip())
    sources = prefix / 'src/lean'
    # bv_decide obtains its LRAT proof from the executable next to lean.
    # The IR runner lives elsewhere, so use the tactic's PATH lookup.
    tool_path = os.pathsep.join((str(prefix / 'bin'), os.environ['PATH']))

    def source(module):
        path = module.replace('.', '/') + '.lean'
        return data / f'{module}.lean' if (data / f'{module}.lean').exists() else sources / path

    for name, deps in fixtures:
        ours, theirs = tmp / name / 'ours', tmp / name / 'theirs'
        for d in (ours, theirs):
            d.mkdir(parents=True)
            # The pinned toolchain, for every `lean` run here, LeanOx's included.
            shutil.copy(root.parent / 'lean-toolchain', d / 'lean-toolchain')
            for m in deps + [name]:
                (d / m.replace('.', '/')).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy(source(m), d / (m.replace('.', '/') + '.lean'))
            shutil.copy(data / f'{name}.use.lean', d / 'Use.lean')
            for m in deps:
                stem = m.replace('.', '/')
                run(['lean', '-o', f'{stem}.olean', f'{stem}.lean'], cwd=d, capture_output=True,
                    check=True, env={**os.environ, 'LEAN_PATH': str(d)})
        stem = name.replace('.', '/')
        expected = run(['lean', '-o', f'{stem}.olean', f'{stem}.lean'], cwd=theirs,
                       text=True, capture_output=True,
                       env={**os.environ, 'LEAN_PATH': str(theirs)}).stdout
        result = run([runner, '-I', built, '-I', installed, '--init', 'Lean', 'Front.compile', '0'],
                     cwd=ours, text=True, capture_output=True, timeout=900,
                     env={**os.environ, 'PATH': tool_path,
                          'LEANOX_FILE': f'{stem}.lean', 'LEAN_PATH': str(ours),
                          'LEANOX_OLEAN': f'{stem}.olean', 'LEANOX_MODULE': name})
        assert result.returncode == 0, result.stdout + result.stderr
        # The runner prints the function's result, empty, as a last line.
        assert result.stdout.endswith('\n'), result.stdout
        messages = result.stdout[:-1]
        assert messages == expected, (messages, expected)
        assert all(l.startswith('link ') for l in result.stderr.splitlines()), result.stderr
        used = [run(['lean', 'Use.lean'], cwd=d, text=True, capture_output=True, check=True,
                    env={**os.environ, 'LEAN_PATH': str(d)}).stdout for d in (ours, theirs)]
        assert used[0] == used[1], used
        assert used[0].count('\n') > 5, used[0]
