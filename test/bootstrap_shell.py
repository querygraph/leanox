"""Rebuild the source shell outside a verified compiler tree and use it."""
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

with TemporaryDirectory() as tmp:
    root = Path(tmp)
    front = Frontend(runner, root / 'front', installed_imports=False)
    compiler = bootstrap_stage.compiler(stage, front.sources, front.import_graph(['Lean']))
    out = Outputs(root)
    # Run.ir must never become an additional input to the stage it tests.
    source = HERE.parent / 'tools/Run.lean'
    messages = []
    for side in [out.theirs, out.ours]:
        _, text = front.compile(side, 'Run', source=source, leanox=side == out.ours,
                                compiler_ir=compiler, extra_env={'LEAN_PATH': str(stage / side.name)})
        messages.append(text)
    compare(*messages)
    out.compare_modules(comparator, jobs, ['Run'])
    print(out.client(DATA / 'Run.use.lean'), end='')

    # Compile the next module directly through the new shell, without Front.compile.
    shell = [runner, '-j', str(jobs), '--fuel', str(2**62 - 1), '-I', out.ours, '-I', compiler,
             '--init', 'Lean', '--entry', 'LeanOx.shell']
    def compile_root(side, command):
        shutil.copy(DATA / 'LeanRoot.lean', side)
        p = run([*command, '-o', 'LeanRoot.olean', 'LeanRoot.lean'], cwd=side,
                env=dict(os.environ, LEAN_PATH=str(stage / side.name)),
                capture_output=True, text=True, timeout=300)
        if p.returncode:
            raise AssertionError(p.stdout + p.stderr)
        return p.stdout, p.stderr

    expected = compile_root(out.theirs, ['lean'])
    actual = compile_root(out.ours, shell)
    for a, b in zip(expected, actual):
        compare(a, b)
    out.compare_modules(comparator, jobs, ['LeanRoot'])
    print(out.client(DATA / 'LeanRoot.use.lean'), end='')
    for module in ['Run', 'LeanRoot']:
        run([build / 'bin/main.exe', 'check', '-j', str(jobs), '-I', out.ours, '-I', compiler,
             out.ours / (module + '.olean')], check=True, env=dict(os.environ, LEANOX_CACHE='off'))
