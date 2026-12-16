"""Exercise the non-module IR format without widening the linked program."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import json
import shutil
import sys

from lake_cli import TOOLCHAIN, executable, toolchain


def check(runner, library=None):
    prefix, env = toolchain()
    lib = library or prefix / 'lib/lean'
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        shutil.copy(TOOLCHAIN, root)

        def invoke(cmd, *args, status=0):
            p = run([*cmd, *args], cwd=root, env=env, capture_output=True, timeout=120)
            assert p.returncode == status, p
            return p.stdout, p.stderr

        def compare(name, *args):
            expected = invoke([prefix / 'bin' / name.lower()], *args)
            for jobs in ('1', '8'):
                actual = invoke(executable(runner, lib, name, '-j', jobs), *args)
                assert actual == expected, (name, args, actual, expected)
            return expected[0]

        # The two executables share the name main. Export a dependency
        # closure, then replay it through Lean's own checker driver.
        data = compare('LeanExport', 'Init.Prelude', '--', 'Nat.add')
        assert b'Nat' in data
        (root / 'add.ndjson').write_bytes(data)
        compare('LeanChecker', '--from-export', 'add.ndjson')
        # Replace the function body with its type. LeanOx also checks
        # primitive bodies against Init, so the detailed diagnostic differs.
        rows = data.splitlines()
        last = json.loads(rows[-1])
        last['def']['value'] = last['def']['type']
        rows[-1] = json.dumps(last).encode()
        (root / 'bad.ndjson').write_bytes(b'\n'.join(rows) + b'\n')
        for cmd in ([prefix / 'bin/leanchecker'], executable(runner, lib, 'LeanChecker')):
            out, _ = invoke(cmd, '--from-export', 'bad.ndjson', status=1)
            assert b'rejects the solution' in out and b'Nat.add' in out, out

        compare('LeanChecker', '-v', 'Init.Prelude')
        # Independent replay tasks share imports and release them separately.
        compare('LeanChecker', '-v', 'Init.Data.Nat.Basic', 'Init.Data.List.Basic')
        compare('LeanChecker', '--fresh', 'Init.Prelude')
        compare('Leanc', '--print-cflags')
        compare('Leanc', '--print-ldflags')

        # An earlier embedded import takes precedence over a later
        # companion. A modular object with missing code is an error.
        first, last = root / 'first', root / 'last'
        for directory, source in [
                (first, 'initialize answer : Nat ← pure 42'),
                (last, 'module\npublic def answer := 13')]:
            directory.mkdir()
            (directory / 'Base.lean').write_text(source + '\n')
            run(['lean', '-o', 'Base.olean', 'Base.lean'], cwd=directory, env=env, check=True)
        entry = first / 'Entry.lean'
        entry.write_text('import Base\ndef main : IO Unit := IO.println answer\n')
        run(['lean', '-o', 'Entry.olean', 'Entry.lean'], cwd=first,
            env=dict(env, LEAN_PATH=str(first)), check=True)

        def command(a, b):
            return executable(runner, lib, 'Entry', '-I', a, '-I', b)
        assert invoke(command(first, last)) == (b'42\n', b'')
        assert invoke(command(last, first)) == (b'13\n', b'')
        (last / 'Base.ir').unlink()
        _, err = invoke(command(last, first), status=1)
        assert b'missing IR companion' in err, err
        print('Embedded entry points, replay, initializers and search order passed')


if __name__ == '__main__':
    check(*(Path(arg).resolve() for arg in sys.argv[1:]))
