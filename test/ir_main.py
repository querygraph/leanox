"""Compare the installed Lean shell on stock Lean and the OxCaml IR interpreter."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import os
import shutil
import sys

from frontend_oracle import build_shell

runner = Path(sys.argv[1]).resolve()
test = Path(__file__).resolve().parent
with TemporaryDirectory() as tmp:
    root = Path(tmp)
    shutil.copy(test.parent / 'lean-toolchain', root)
    lib = run(['lean', '--print-libdir'], cwd=root, text=True, capture_output=True,
              check=True).stdout.strip()

    def invoke(*args):
        return run(args, cwd=root, text=True, capture_output=True, timeout=180,
                   env=dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, lib])))

    for args in [('--compile', 'Run.lean'), ('--compile', 'a', 'b', 'extra'),
                 ('--calls', 'missing', '--compile', 'a', 'b')]:
        invalid = invoke(runner, *args)
        assert invalid.returncode and '--compile SOURCE OUTPUT' in invalid.stderr, invalid
    build_shell(runner, lib, root)
    command = [runner, '-I', root, '-I', lib, '--init', 'Lean', '--entry', 'LeanOx.run']
    args = ['Example.lean', 'a b', '', 'λ', '--flag']
    for source, code in [
        ('def main : IO UInt32 := pure 4294967295', 255),
        ('def main (xs : List String) : IO UInt32 := do IO.println xs; return 37', 37),
        ('def main : IO Unit := IO.println "unit"', 0),
        ('def main (xs : List String) : IO Unit := IO.println xs.reverse', 0),
        ('def main : IO PUnit := pure .unit', 0),
        ('def main (_ : List String) : IO PUnit := pure .unit', 0),
        ('def main : IO Unit := throw (IO.userError "rejected")', 1),
        # LakeMain.main is linked but is absent from this environment.
        ('def unrelated := 42', 1),
    ]:
        (root / args[0]).write_text(source + '\n')
        oracle = invoke('lean', '--run', *args)
        assert oracle.returncode == code, oracle
        actual = invoke(*command, *args)
        assert actual.returncode == code, actual
        assert actual.stdout == oracle.stdout, (actual, oracle)
        assert actual.stderr == oracle.stderr, (actual, oracle)
    print('Lean --run agrees on both arities, all result types, IO errors and missing main')

    shell = [*command[:-1], 'LeanOx.shell']
    # Lean derives its installation prefix from the executable, even
    # when the imported library comes from a different installation.
    for flags, relative in [
        (['--print-prefix'], Path('.')),
        (['--print-libdir'], Path('lib/lean')),
        (['--print-libdir', '--print-prefix'], Path('.')),
    ]:
        for entry, prefix in [(['lean'], Path(lib).parent.parent), (shell, runner.parent.parent)]:
            result = invoke(*entry, *flags)
            assert result.returncode == 0 and not result.stderr, result
            assert result.stdout == str(prefix / relative) + '\n', result
    (root / args[0]).write_text(
        'def main (xs : List String) : IO UInt32 := do IO.println xs; return 23\n')
    # The upstream option scanner keeps a partially consumed run cluster.
    shutil.copy(root / args[0], root / '-qrV')
    for options, status in [
        (['--features'], 0),
        ([args[0], '--version'], 0),
        (['ignored.lean', '--run', *args], 23),
        ([args[0], '-q', '--'], 0),
        ([args[0], '-o', 'Example.olean', '-i', 'Example.ilean', '--json'], 0),
        (['-qadPV'], 0),
        (['-qDpp.universes=true', '-qr', *args, '--features'], 23),
        (['-qrV', '--flag'], 23),
        (['-qD', 'pp.universes=true', '-V'], 0),
        (['--short-version'], 0),
        (['--version'], 0),
        (['--trust=bad'], 1),
        (['-q', '-Dpp.universes=true', '--root=.', '--run', *args, '-V'], 23),
        (['-D', 'pp.universes=true', '--', args[0]], 0),
        (['--deps-json', args[0]], 0),
        (['--o=Example.olean', '-i', 'Example.ilean', args[0]], 0),
    ]:
        outputs = [root / f'Example.{ext}' for ext in ('olean', 'ilean')]
        for path in outputs:
            path.unlink(missing_ok=True)
        oracle = invoke('lean', *options)
        assert oracle.returncode == status, oracle
        expected = [path.is_file() for path in outputs]
        for path in outputs:
            path.unlink(missing_ok=True)
        actual = invoke(*shell, *options)
        assert actual.returncode == status, actual
        assert actual.stdout == oracle.stdout, (actual, oracle)
        assert actual.stderr == oracle.stderr, (actual, oracle)
        assert [path.is_file() for path in outputs] == expected, actual
    print('Shell options agree on early exits, validation, arguments, dependencies and outputs')
    (root / 'Client.lean').write_text('import Example\n#check main\n')
    client = invoke('lean', 'Client.lean')
    assert not client.returncode and 'main' in client.stdout, client
    # Use a high threshold so only cumulative totals appear. Native
    # startup and interpreter timings differ between the two runtimes.
    (root / 'Profile.lean').write_text('theorem answer : (42 : Nat) = 42 := rfl\n')
    for program in (['lean'], shell):
        result = invoke(*program, '--profile', '-Dprofiler.threshold=600000', 'Profile.lean')
        assert result.returncode == 0 and not result.stdout, result
        header, *rows = result.stderr.splitlines()
        assert header == 'cumulative profiling times:', result
        categories = {row.strip().rsplit(' ', 1)[0] for row in rows}
        assert {'import', 'parsing', 'elaboration', 'typeclass inference', 'type checking'} <= categories, result

    unsupported = invoke(*shell, '--timeout=1', args[0])
    assert unsupported.returncode == 1 and 'Unknown command line option' in unsupported.stderr, unsupported
