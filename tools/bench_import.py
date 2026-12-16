"""Compare Lake configuration import with and without extension initialization."""
from pathlib import Path
from statistics import median
from subprocess import run
from tempfile import TemporaryDirectory
import shutil
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'test'))
from lake_cli import demo, toolchain


def main():
    jobs = int(sys.argv[1])
    if jobs < 1:
        sys.exit('choose a positive number of link domains')
    runner = Path('_build/default/tools/ir_run.exe').resolve()
    prefix, env = toolchain()
    lib = prefix / 'lib/lean'
    samples = {'core': [], 'extensions': []}
    counts = set()
    with TemporaryDirectory() as tmp:
        project = Path(tmp) / 'project'
        cache = demo(project)
        run([prefix / 'bin/lake', 'setup-file', 'Demo.lean'], cwd=project,
            env=env, check=True, capture_output=True)
        probe = Path(tmp) / 'probe'
        probe.mkdir()
        shutil.copy(Path(__file__).with_name('ImportBench.lean'), probe)
        run([prefix / 'bin/lean', '-o', 'ImportBench.olean', 'ImportBench.lean'],
            cwd=probe, env=env, check=True)
        env['LEAN_PATH'] = str(lib)
        command = [runner, '-j', str(jobs), '-I', lib, '-I', probe, '--init', 'LakeMain',
                   '--fuel', str(2**62 - 1), 'benchImport', "'" + str(cache)]

        def measure(mode):
            p = run([*command, "'" + mode], cwd=probe, text=True, env=env,
                    capture_output=True, timeout=120)
            if p.returncode:
                sys.exit(p.stdout + p.stderr)
            *callbacks, summary = p.stdout.splitlines()
            modules, constants, read, finalize = map(int, summary.split())
            counts.add((modules, constants))
            return (read, finalize), callbacks

        for i in range(3):
            for mode in (samples if i % 2 == 0 else reversed(samples)):
                times, _ = measure(mode)
                samples[mode].append(times)
        _, callbacks = measure('profile')
    if len(counts) != 1:
        sys.exit(f'inconsistent imports: {counts}')
    modules, constants = counts.pop()
    print(f'{modules} modules, {constants} constants. Minimum/median ms')
    for mode, rows in samples.items():
        print(mode, *(f'{label} {min(xs)}/{median(xs)}'
              for label, xs in zip(['read', 'finalize'], zip(*rows))))

    report(callbacks)


def report(lines):
    callbacks = []
    loops = {}
    for line in lines:
        if line.startswith('loop '):
            _, ns, count, total, name = line.split(' ', 4)
            loops[name] = f'  control {int(ns) / 1e6:7.2f} ms  {count}/{total} global'
        else:
            ns, name = line.split(' ', 1)
            callbacks.append((int(ns), name))
    if not callbacks or not loops:
        sys.exit('missing extension callback or traversal measurements')
    print(f'Separate profile of {len(callbacks)} callbacks, {len(loops)} scoped controls')
    for ns, name in sorted(callbacks, reverse=True)[:10]:
        print(f'{ns / 1e6:8.2f} ms  {name}{loops.get(name, "")}')


if __name__ == '__main__':
    main()
