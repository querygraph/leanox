"""Build native and IR artifacts together and compare their initialization."""
import os
from pathlib import Path
import shutil
from subprocess import run
import sys
from tempfile import TemporaryDirectory

runner = Path(sys.argv[1]).resolve()
test = Path(__file__).resolve().parent
with TemporaryDirectory() as tmp:
    root = Path(tmp) / 'plugin test'
    shutil.copytree(test / 'data/plugin', root)
    shutil.copy(test.parent / 'lean-toolchain', root)

    def invoke(*args, check=True):
        p = run(args, cwd=root, env=dict(os.environ, LEAN_PATH=str(root)),
                capture_output=True, text=True, timeout=90)
        if check and p.returncode:
            raise AssertionError(p.stdout + p.stderr)
        return p

    libdir = invoke('lean', '--print-libdir').stdout.strip()
    modules = ['Registry', 'Inner', 'Outer', 'Broken']
    for name in modules + ['Driver']:
        invoke('lean', '-o', name + '.olean', '-c', name + '.c', name + '.lean')
    library = root / 'libOuter.so'
    invoke('leanc', '-shared', '-fPIC', '-DLEAN_EXPORTING', '-Wl,-rpath,' + libdir,
           *(name + '.c' for name in modules), '-o', library)

    calls = [0, 0, 1, 1]
    (root / 'Oracle.lean').write_text('import Driver\n' + ''.join(
        f'#eval do IO.println (← pluginProbe {n})\n' for n in calls))
    events = root / 'events'
    expected = invoke('lean', 'Oracle.lean').stdout
    trace = events.read_text()
    assert trace == 'inner\nouter 1\nbroken\n', trace
    assert expected == 'loaded\nloaded\ncaught plugin rejected\nloaded\n', expected

    cmd = [runner, '-I', root, '-I', libdir]
    bindings = []
    for name in modules[1:]:
        bindings += ['--plugin-ir', library, 'initialize_' + name, name]
    for jobs, batch, output, log in [(1, calls, expected, trace),
                                     (8, [0]*64, 'loaded\n'*64, 'inner\nouter 1\n')]:
        events.unlink()
        (root / 'calls').write_text(''.join(f'pluginProbe {n}\n' for n in batch))
        result = invoke(*cmd, *bindings, '-j', str(jobs), '--calls', 'calls')
        assert result.stdout == output, result.stdout
        assert events.read_text() == log, events.read_text()

    events.unlink()
    result = invoke(*cmd, *bindings, 'pluginTasks', '64')
    assert result.stdout == 'all loaded\n', result.stdout
    assert events.read_text() == 'inner\nouter 1\n'
    events.unlink()
    # The right library alone does not authorize a different symbol.
    missing = invoke(*cmd, *bindings[:4], 'pluginProbe', '0', check=False)
    assert missing.returncode and 'no IR plugin binding' in missing.stdout, missing
    assert not events.exists()

    for invalid, message in [(bindings * 2, 'duplicate IR plugin binding'),
                             (bindings[:3] + ['Unknown'], 'missing IR or object file')]:
        bad = invoke(*cmd, *invalid, 'pluginProbe', '0', check=False)
        assert bad.returncode and message in bad.stdout + bad.stderr, bad
    assert not events.exists()
