#!/usr/bin/env python3
"""Ask LeanOx's kernel what slean's random generators ask Lean's.

usage: kernel_fuzz.py LEANOX [--slean DIR] [--seed S] [--cases N] [--keep DIR] [FAMILY ...]

The generators are slean's tests/kernel-fuzz/*.lean (Apache 2), read from
its clone. A case is its number, so a failure names its case again.
Stock Lean answers each question and stores it in an .olean file
unchecked (tools/fuzz/Recorder.lean); LeanOx then checks the file with
one worker and with eight. A verdict that differs is printed and the
script fails. The settings are the families' own environment variables.
"""
import argparse
import os
import re
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

MODES = {
    'equations': [{}, {'KERNEL_FUZZ_BAD': '1'}, {'KERNEL_FUZZ_DECLS': '1'}, {'KERNEL_FUZZ_ASK': '1'}],
    'inductive': [{}, {'KERNEL_FUZZ_ODD': '1'}],
}
# The arithmetic family asks 48 large questions a case.
SHARE = {'arithmetic': 20}
# LeanOx refuses numbers past its own size limit, which is below Lean's.
BUDGET = 'numeral budget'
# Its verdicts depend on what Lean's caches held from earlier questions.
# LeanOx does not copy those caches, and the terms are equal in any case.
OPTIONAL = {'history'}
ASKED = [(r'\.addDeclCore\b', '.askDecl'),
         (r'\bKernel\.isDefEq\b', 'Recorder.isDefEq'),
         (r'\bKernel\.whnf\b', 'Recorder.whnf')]

args = argparse.ArgumentParser()
args.add_argument('leanox', type=Path)
args.add_argument('--slean', type=Path, default=Path.home() / 'src/lean/slean')
args.add_argument('--seed', type=int, default=1)
args.add_argument('--cases', type=int, default=200)
args.add_argument('--keep', type=Path)
args.add_argument('families', nargs='*')
args = args.parse_args()

leanox = args.leanox.resolve()
source = args.slean / 'tests/kernel-fuzz'
families = args.families or sorted({p.stem for p in source.glob('*.lean')} - OPTIONAL)
if not families:
    sys.exit(f'no generators in {source}')
# The Lean this repository pins, not elan's default.
here = Path(__file__).resolve().parent
toolchain = Path(subprocess.check_output(['lean', '--print-prefix'], cwd=here, text=True).strip())
library = toolchain / 'lib/lean'


def lean(directory, name, settings):
    env = os.environ | {'LEAN_PATH': str(directory)} | settings
    return subprocess.run([toolchain / 'bin/lean', '-o', f'{name}.olean', f'{name}.lean'],
                          cwd=directory, env=env, text=True, capture_output=True)


def record(directory, family, settings):
    """Stock Lean's verdict by declaration name, and why others were skipped."""
    text = (source / f'{family}.lean').read_text()
    text = text.replace('import Lean\n', 'import Lean\nimport Recorder\n', 1)
    # What a family builds on may be refused by this version of Lean.
    text = re.sub(r'^open Lean$', 'open Lean\nset_option debug.skipKernelTC true', text, count=1, flags=re.M)
    for pattern, new in ASKED:
        text = re.sub(pattern, new, text)
    (directory / 'Case.lean').write_text(text + '\nrun_meta Recorder.finish\n')
    run = lean(directory, 'Case', settings)
    if run.returncode:
        sys.exit(f'{family}: the generator failed\n{run.stdout[-3000:]}{run.stderr[-3000:]}')
    verdicts, skipped = {}, Counter()
    for line in run.stdout.splitlines():
        if line.startswith('RECORDED '):
            _, verdict, *names = line.split(' ')
            if verdict == 'skipped':
                skipped[names[0]] += 1
            else:
                verdicts[tuple(names)] = verdict
    return verdicts, skipped


def refused(directory, jobs):
    """The declarations LeanOx refuses, with its reasons."""
    env = os.environ | {'LEANOX_CACHE': 'off'}
    run = subprocess.run([leanox, 'check', '-I', '.', '-I', library, '-j', str(jobs), 'Case.olean'],
                         cwd=directory, env=env, text=True, capture_output=True, errors='replace')
    out = run.stdout + run.stderr
    found = dict(re.findall(r'^Case\.olean \(environment position \d+\): (.*?): (.*)$', out, re.M))
    count = re.search(r'(\d+) declarations, (\d+) errors', out)
    if not count or run.returncode not in (0, 1) or int(count[2]) != len(found):
        sys.exit(f'LeanOx did not finish: exit {run.returncode}\n{out[-3000:]}')
    return found


def compare(directory, family, settings):
    settings = {'KERNEL_FUZZ_SEED': str(args.seed),
                'KERNEL_FUZZ_COUNT': str(max(1, args.cases // SHARE.get(family, 1)))} | settings
    verdicts, skipped = record(directory, family, settings)
    if not verdicts:
        sys.exit(f'{family}: nothing was recorded')
    wrong = 0
    for jobs in (1, 8):
        found = refused(directory, jobs)
        for names, verdict in verdicts.items():
            # A block's constructors and recursors are named after it.
            reasons = [(n, why) for n, why in found.items()
                       if any(n == m or n.startswith(m + '.') for m in names)]
            if verdict == 'accept' and any(BUDGET in why for _, why in reasons):
                skipped['over budget'] += jobs == 1
            elif (verdict == 'reject') != bool(reasons):
                wrong += 1
                print(f'  -j {jobs} {names[0]}: Lean {verdict}s, LeanOx '
                      + (f'refuses: {reasons[0][1][:200]}' if reasons else 'accepts'))
    counts = Counter(verdicts.values())
    mode = ' '.join(k.removeprefix('KERNEL_FUZZ_').lower() for k in settings if k[12:] not in ('SEED', 'COUNT'))
    print(f'{family} {mode or "plain"}: {counts["accept"]} accepted, {counts["reject"]} refused, '
          f'skipped {dict(skipped)}, {wrong} differ', flush=True)
    return wrong


with tempfile.TemporaryDirectory() as tmp:
    directory = args.keep or Path(tmp)
    directory.mkdir(exist_ok=True)
    (directory / 'Recorder.lean').write_text((here / 'fuzz/Recorder.lean').read_text())
    built = lean(directory, 'Recorder', {})
    if built.returncode:
        sys.exit(built.stdout + built.stderr)
    total = sum(compare(directory, f, s) for f in families for s in MODES.get(f, [{}]))
sys.exit(f'{total} verdicts differ' if total else 0)
