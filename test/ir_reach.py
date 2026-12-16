"""The static initializer inventory agrees with executing the pinned library."""
import os
from pathlib import Path
import re
from subprocess import run
import sys
from tempfile import TemporaryDirectory

scan, runner = sys.argv[1:]
lib = run(['lean', '--print-libdir'], check=True, capture_output=True, text=True).stdout.strip()


def inventory(module, *entries):
    result = run([scan, lib, '8', module, *entries], check=True, capture_output=True, text=True)
    counts = re.match(r'(\d+) modules, \d+ initialization actions, (\d+) initialized values',
                      result.stdout)
    assert counts, result.stdout
    modules, values = counts.groups()
    actual = run([runner, '-I', lib, '-j', '8', '--init', module, '--calls', os.devnull],
                 check=True, capture_output=True, text=True, env=dict(os.environ, LEANOX_INIT_COUNT='1'))
    assert f'initialized {modules} modules, {values} values' in actual.stderr, actual.stderr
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

# A partial tree must not report the missing dependencies as covered.
with TemporaryDirectory() as tmp:
    for filename in ['Init.olean', 'Init.ir', 'Init.ir.sig']:
        (Path(tmp) / filename).symlink_to(Path(lib) / filename)
    partial = run([scan, tmp, '1', 'Init'], capture_output=True, text=True)
    assert partial.returncode and 'missing import' in partial.stderr, partial
