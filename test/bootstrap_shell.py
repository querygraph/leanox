"""Rebuild the source shell, have it compile itself, then use the result."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import os
import shutil
import sys

import bootstrap_stage
from frontend_oracle import DATA, HERE, Frontend, Outputs, compare

stage = Path(sys.argv[1]).resolve()
jobs = int(sys.argv[2])
build = HERE.parent / '_build/default'
runner = build / 'tools/ir_run.exe'
comparator = build / 'tools/compare_modules.exe'


def compile_with(side, command, source):
    shutil.copy(source, side)
    env = dict(os.environ, LEAN_PATH=str(stage / side.name))
    if side.name == 'ours':
        env['PATH'] = os.devnull
    p = run([*command, '-o', source.stem + '.olean', source.name], cwd=side,
            env=env, capture_output=True, text=True, timeout=300)
    if p.returncode:
        raise AssertionError(p.stdout + p.stderr)
    return p.stdout, p.stderr


def check_pair(root, front, compiler, source, shell=None):
    # Each generation has a separate search root. No compiler sees its
    # own output or modifies the exact set of IR files in its input.
    out = Outputs(root)
    name = source.stem
    expected = compile_with(out.theirs, ['lean'], source)
    if shell is None:
        _, text = front.compile(out.ours, name, source=source, leanox=True,
                                compiler_ir=compiler, extra_env={'LEAN_PATH': str(compiler), 'PATH': os.devnull})
        actual = text, ''
    else:
        command = [runner, '-j', str(jobs), '--fuel', str(2**62 - 1), '-I', shell, '-I', compiler,
                   '--init', 'Lean', '--entry', 'LeanOx.shell']
        actual = compile_with(out.ours, command, source)
    for a, b in zip(expected, actual):
        compare(a, b)
    out.compare_modules(comparator, jobs, [name])
    if name == 'Run':
        bootstrap_stage.compare_ir(root, comparator, jobs, [name])
    run([build / 'bin/main.exe', 'check', '-j', str(jobs), '-I', out.ours, '-I', compiler,
         out.ours / (name + '.olean')], check=True, env=dict(os.environ, LEANOX_CACHE='off'))
    print(out.client(DATA / (name + '.use.lean')), end='', flush=True)
    return out.ours


with TemporaryDirectory() as tmp:
    root = Path(tmp)
    front = Frontend(runner, installed_imports=False)
    compiler = bootstrap_stage.checked_compiler(stage, front, comparator, jobs)
    source = HERE.parent / 'tools/Run.lean'
    seed = check_pair(root / 'seed', front, compiler, source)
    rebuilt = check_pair(root / 'rebuilt', front, compiler, source, seed)
    check_pair(root / 'client', front, compiler, DATA / 'LeanRoot.lean', rebuilt)
