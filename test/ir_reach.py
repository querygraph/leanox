"""The static initializer inventory agrees with executing the pinned library."""
import os
from pathlib import Path
import re
from subprocess import run
import sys
from tempfile import TemporaryDirectory

scan, runner = sys.argv[1:]
lib = run(['lean', '--print-libdir'], check=True, capture_output=True, text=True).stdout.strip()


def initialized(report):
    counts = re.match(r'(\d+) modules, \d+ initialization actions, (\d+) initialized values',
                      report)
    assert counts, report
    return f'initialized {counts[1]} modules, {counts[2]} values'


def inventory(module, *entries):
    result = run([scan, lib, '8', module, *entries], check=True, capture_output=True, text=True)
    expected = initialized(result.stdout)
    actual = run([runner, '-I', lib, '-j', '8', '--root', module, '--init', module, '--calls', os.devnull],
                 check=True, capture_output=True, text=True, env=dict(os.environ, LEANOX_INIT_COUNT='1'))
    assert expected in actual.stderr, actual.stderr
    return result.stdout


startup = inventory('Init')
eager = run([scan, '--constants', lib, '1', 'Init'], check=True, capture_output=True, text=True).stdout
assert eager.splitlines()[0] == startup.splitlines()[0]
assert re.search(r'^[1-9]\d* additional constant roots$', eager, re.M), eager
assert ', 0 open externs reached' in eager, eager
frontend = inventory('Lean', 'Lean.Elab.runFrontend')
assert ', 1 open externs reached' in frontend, frontend
assert 'Lean.Dynlib.Symbol.runAsInit' in frontend, frontend
print(frontend)
for name in ('LeanChecker', 'LeanExport', 'Leanc'):
    print(inventory(name, 'main'))

# A partial tree must not report the missing dependencies as covered.
with TemporaryDirectory() as tmp:
    for filename in ['Init.olean', 'Init.ir', 'Init.ir.sig']:
        (Path(tmp) / filename).symlink_to(Path(lib) / filename)
    partial = run([scan, tmp, '1', 'Init'], capture_output=True, text=True)
    assert partial.returncode and 'missing IR module' in partial.stderr, partial
    missing = run([runner, '-I', tmp, '--root', 'Init', '--calls', os.devnull],
                  capture_output=True, text=True)
    assert missing.returncode and 'missing IR module' in missing.stderr, missing

# An unrelated program under another -I directory must never be opened.
# Duplicate roots and an explicit initializer must not repeat any action.
with TemporaryDirectory() as tmp:
    (Path(tmp) / 'Broken.ir').write_bytes(b'not a module')
    for jobs in ('1', '8'):
        args = [runner, '-I', tmp, '-I', lib, '-j', jobs, '--root', 'Init.Prelude',
                '--root', 'Init', '--init', 'Init', '--calls', os.devnull]
        p = run(args, text=True, capture_output=True, check=True,
                env=dict(os.environ, LEANOX_INIT_COUNT='1'))
        assert initialized(startup) in p.stderr, p
