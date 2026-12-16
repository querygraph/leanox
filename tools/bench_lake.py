"""Compare Lake startup, configuration and incremental builds with stock Lake."""
from argparse import ArgumentParser
from pathlib import Path
from statistics import median
from subprocess import run
from tempfile import TemporaryDirectory
from time import perf_counter
import json
import shutil
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'test'))
from lake_cli import demo, lake_main, toolchain


def configuration(root, timed):
    cache = demo(root)
    startup, version = timed('--version')
    fresh, setup = timed('setup-file', 'Demo.lean')
    stamp = cache.stat().st_mtime_ns
    cached, again = timed('setup-file', 'Demo.lean')
    assert json.loads(setup)['package'] == 'demo' and setup == again
    assert cache.stat().st_mtime_ns == stamp
    return (startup, cached, fresh), (version, setup)


def incremental(root, timed):
    demo(root)
    (root / 'lakefile.lean').unlink()
    (root / 'lakefile.toml').write_text('name = "demo"\n[[lean_lib]]\nname = "Demo"\n')
    source = root / 'Demo.lean'
    obj = root / '.lake/build/lib/lean/Demo.olean'
    trace = obj.with_suffix('.trace')
    build = ('-q', 'build', 'Demo')
    timed(*build)
    stamp = obj.stat().st_mtime_ns
    original = trace.read_bytes()
    noop, _ = timed(*build)
    setup_time, setup = timed('setup-file', source.name)
    assert json.loads(setup)['package'] == 'demo'
    assert obj.stat().st_mtime_ns == stamp and trace.read_bytes() == original
    with source.open('a') as f:
        f.write('-- incremental edit\n')
    rebuild, _ = timed(*build)
    assert trace.read_bytes() != original, 'edit failed to invalidate the build trace'
    return (noop, setup_time, rebuild), (setup, obj.read_bytes())


def measure(root, scenario, command, env):
    def timed(*args):
        start = perf_counter()
        p = run([*command, *args], cwd=root, env=env, text=True, capture_output=True,
                check=True, timeout=120)
        return perf_counter() - start, p.stdout

    if root.exists():
        shutil.rmtree(root)
    return scenario(root, timed)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--incremental', action='store_true', help='use a TOML project and edit Demo.lean')
    parser.add_argument('jobs', type=int)
    parser.add_argument('runner', type=Path, nargs='+')
    args = parser.parse_args()
    runners, jobs = args.runner, args.jobs
    if len(runners) > 2 or jobs < 1 or (len(runners) == 1 and jobs == 1):
        parser.error('compare one runner at JOBS >= 2 or two runners at JOBS >= 1')
    scenario = incremental if args.incremental else configuration
    prefix, env = toolchain()
    commands = {'stock': [prefix / 'bin/lake']}
    if len(runners) == 1:
        variants = [('serial', runners[0], 1), ('parallel', runners[0], jobs)]
    else:
        variants = [('before', runners[0], jobs), ('after', runners[1], jobs)]
    for label, runner, n in variants:
        commands[label] = lake_main(runner, prefix / 'lib/lean', '-j', str(n))
    samples = {name: [] for name in commands}
    with TemporaryDirectory() as tmp:
        root = Path(tmp) / 'project'
        order = list(commands)
        for i in range(3):
            for name in (order if i % 2 == 0 else reversed(order)):
                times, result = measure(root, scenario, commands[name], env)
                if name == 'stock' and i == 0:
                    oracle = result
                assert result == oracle
                samples[name].append(times)
                print(name, *[round(t, 4) for t in times], flush=True)
    labels = 'no-op, setup, one edit' if args.incremental else '--version, cached setup, fresh setup'
    print('Seconds min/median for', labels)
    for name, rows in samples.items():
        print(name, *(f'{min(ts):.4f}/{median(ts):.4f}' for ts in zip(*rows)))


if __name__ == '__main__':
    main()
