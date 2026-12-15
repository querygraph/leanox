"""The IR evaluator agrees with standard Lean on a compiled module.

Lake builds test/data/ir/Probe.lean. Standard Lean evaluates each entry
point at several arguments. The evaluator then runs the same calls from
the IR companions of the probe and of the installed library, on one
domain and on several, and must print the same bytes."""
from difflib import unified_diff
from pathlib import Path
from subprocess import run
import os
import sys
from tempfile import TemporaryDirectory

runner = str(Path(sys.argv[1]).resolve())
root = Path(__file__).resolve().parent
pure = ('sumTo ranges digits arrays lists big strings chars words hashing json '
        'options names structures thunks signedWords floats runtimeMisc identities expressions '
        'printed metavariables').split()
actions = ('refs files tasks processes timers sockets initialized oleans '
           'imported droppedPromises kernelQueries kernelAdds inductiveAdds regionSave').split()
arguments = (0, 7, 64, 41, 168, 300)

with TemporaryDirectory() as tmp:
    package = Path(tmp) / 'package'
    package.mkdir()
    (package / 'lean-toolchain').write_text((root.parent / 'lean-toolchain').read_text())
    (package / 'lakefile.toml').write_text('name = "probe"\n[[lean_lib]]\nname = "Probe"\n')
    (package / 'Probe.lean').write_text((root / 'data/ir/Probe.lean').read_text())
    run(['lake', 'build', 'Probe'], cwd=package, capture_output=True, check=True)
    built = package / '.lake/build/lib/lean'
    installed = run(['lean', '--print-libdir'], text=True, capture_output=True,
                    check=True).stdout.strip()

    calls = [(f, n) for f in pure + actions for n in arguments]
    script = Path(tmp) / 'Run.lean'
    script.write_text('import Probe\n' + ''.join(
        f'#eval do IO.println (← {f} {n})\n' if f in actions else f'#eval IO.println ({f} {n})\n'
        for f, n in calls))
    expected = run(['lean', script], text=True, capture_output=True, check=True,
                   env={**os.environ, 'LEAN_PATH': str(built)}).stdout
    assert expected.count('\n') >= len(calls), expected

    listing = Path(tmp) / 'calls.txt'
    listing.write_text(''.join(f'{f} {n}\n' for f, n in calls))
    for jobs in ('1', '8'):
        result = run([runner, '-j', jobs, '-I', built, '-I', installed, '--calls', listing],
                     text=True, capture_output=True, timeout=600)
        assert result.returncode == 0, result.stdout + result.stderr
        if result.stdout != expected:
            raise AssertionError(''.join(unified_diff(
                expected.splitlines(keepends=True), result.stdout.splitlines(keepends=True),
                fromfile='Lean', tofile=f'LeanOx (-j {jobs})')))

    # A step budget bounds each call, and a failure names the call's problem.
    result = run([runner, '-I', built, '-I', installed, '--fuel', '50', 'hashing', '64'],
                 text=True, capture_output=True, timeout=600)
    assert result.returncode == 1 and 'IR step budget exhausted' in result.stdout, result.stdout
    result = run([runner, '-I', built, '-I', installed, 'missing', '1'],
                 text=True, capture_output=True, timeout=600)
    assert result.returncode == 1 and 'unknown function missing' in result.stdout, result.stdout
