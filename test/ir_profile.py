"""Check Lean's two profiler streams and accounting independently of speed."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import math
import re
import shutil
import sys

duration = re.compile(r'(\d+(?:\.\d+)?(?:e[+-]?\d+)?)(ms|s)\b')


def snapshot(text):
    return dict(line.strip().split() for line in text.splitlines() if line.startswith('\t'))


def milliseconds(match):
    return float(match[1]) * (1000 if match[2] == 's' else 1)


def check(result):
    nanos, reports = result.stdout.split('\n', 1)
    first, second, outer = map(milliseconds, duration.finditer(reports))
    # Allow for rounding to three significant figures. The measured span
    # includes reporting overhead, so only the upper bound is meaningful.
    assert first + second + outer <= int(nanos) / 1e6 * 1.02, result
    _, before, after = result.stderr.split('cumulative profiling times:\n')
    initial, final = snapshot(before), snapshot(after)
    assert initial.items() <= final.items(), result
    child = milliseconds(duration.fullmatch(initial['child']))
    assert math.isclose(child, first + second, rel_tol=0.02), result
    assert milliseconds(duration.fullmatch(initial['suppressed'])) >= 15, result
    return duration.sub('#', reports), duration.sub('#', result.stderr)


runner = Path(sys.argv[1]).resolve()
test = Path(__file__).resolve().parent
with TemporaryDirectory() as tmp:
    shutil.copy(test.parent / 'lean-toolchain', tmp)
    shutil.copy(test / 'data/ProfileProbe.lean', tmp)

    def invoke(*args):
        return run(args, cwd=tmp, text=True, capture_output=True, check=True, timeout=90)

    lib = invoke('lean', '--print-libdir').stdout.strip()
    invoke('lean', '-o', 'ProfileProbe.olean', 'ProfileProbe.lean')
    expected = check(invoke('lean', '--run', 'ProfileProbe.lean'))
    for jobs in ('1', '8'):
        actual = check(invoke(runner, '-j', jobs, '-I', tmp, '-I', lib, '--entry', 'runProfile'))
        assert actual == expected, (jobs, expected, actual)
