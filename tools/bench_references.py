"""Compare release kernels on a common export or an installed Lean module."""
from argparse import ArgumentParser
import os
from pathlib import Path
import re
from statistics import median
from subprocess import run
from tempfile import TemporaryDirectory

from bench_compare import LEANOX, ROOT, out, timed_output


def revision(repo):
    return out(['git', '-C', repo, 'rev-parse', '--short', 'HEAD'])


def build(repo, package, binary, target=None):
    target = (target or repo / 'target').resolve()
    head = revision(repo)
    run(['cargo', 'build', '--release', '--locked', '--target-dir', target, '-p', package, '--bin', binary],
        cwd=repo, check=True)
    if revision(repo) != head:
        raise SystemExit(f'{repo} changed during the build')
    print(binary, head, flush=True)
    return target / 'release' / binary


def measure(cases, jobs, rounds):
    env = dict(os.environ, LEANOX_CACHE='off', LEANOX_LOAD_JOBS=jobs)
    results = {label: [] for label, _, _ in cases}
    verdicts = {}
    # Warm each program once. Rotate who starts each measured round.
    for i in range(rounds + 1):
        for label, cmd, pattern in cases:
            seconds, rss, output = timed_output(cmd, env)
            verdict = re.search(pattern, output, re.MULTILINE)
            instructions = re.search(r'(\d+)\s+instructions retired', output)
            # macOS's footprint leaves out clean file pages, which the
            # resident set counts and the system reclaims under pressure.
            footprint = re.search(r'(\d+)\s+peak memory footprint', output)
            if not verdict or not instructions or not footprint or 'leanox: store cache' in output:
                raise SystemExit(f'Unexpected result from {label}\n{output[-2000:]}')
            if verdicts.setdefault(label, verdict[0]) != verdict[0]:
                raise SystemExit(f'Inconsistent verdict from {label}')
            if i:
                results[label].append((seconds, int(footprint[1]) / 1e6, rss / 1e6, int(instructions[1]) / 1e9))
        if i:
            cases = cases[1:] + cases[:1]
    print(f'Workers {jobs}, rounds {rounds}, minimum/median wall s, peak footprint MB, peak resident MB, instructions B')
    for label, rows in results.items():
        print(label, *(f'{min(xs):.3f}/{median(xs):.3f}' for xs in zip(*rows)), verdicts[label])


def main():
    refs = Path.home() / 'src/lean'
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('input', help='export.ndjson or installed module name')
    parser.add_argument('-j', '--jobs', type=int, default=8)
    parser.add_argument('--rounds', type=int, default=6)
    parser.add_argument('--slean', type=Path, default=refs / 'slean')
    parser.add_argument('--slean-target', type=Path)
    parser.add_argument('--gruszka', type=Path, default=refs / 'gruszka')
    parser.add_argument('--packed', action='store_true', help='also time Gruszka after susz pack')
    parser.add_argument('--path', type=Path, action='append', default=[],
                        help='a further .olean directory, searched before the toolchain (repeatable)')
    args = parser.parse_args()
    export = args.input.endswith('.ndjson')
    if args.jobs < 1 or args.rounds < 1:
        parser.error('jobs and rounds must be positive')
    if args.packed and not export:
        parser.error('--packed requires an NDJSON export')
    lib = Path(out(['lean', '--print-libdir']))
    # A module is looked up as Lean does: the given directories, then the toolchain's.
    dirs = [*args.path, lib]
    relative = args.input.replace('.', '/') + '.olean'
    source = Path(args.input) if export else next(
        (d / relative for d in dirs if (d / relative).is_file()), lib / relative)
    if not source.is_file():
        parser.error(f'missing input {source}')
    print('LeanOx', revision(ROOT), source, flush=True)
    jobs = str(args.jobs)
    slean = build(args.slean, 'slean-kernel', 'slean-kcheck', args.slean_target)
    inputs = [source] if export else ['--olean', f'--roots={args.input}', *dirs, '--cold-proofs']
    # LeanOx searches only the given -I directories when there are any, so the toolchain's goes last.
    includes = [arg for d in dirs for arg in ('-I', d)] if args.path else []
    cases = [
        ('LeanOx', [LEANOX, 'check', *includes, '-j', jobs, source], r'^\d+ declarations, 0 errors'),
        ('slean', [slean, 'check', *inputs, '-j', jobs], r'accepted \d+ declarations'),
    ]
    with TemporaryDirectory() as tmp:
        if export:
            gruszka = build(args.gruszka, 'gruszka', 'gruszka')
            cases.append(('Gruszka', [gruszka, source, jobs], r'^accepted$'))
            if args.packed:
                packed = Path(tmp) / 'input.susz'
                run(['susz', 'pack', source, packed], check=True)
                cases.append(('Gruszka-prepacked', [gruszka, packed, jobs], r'^accepted$'))
        measure(cases, jobs, args.rounds)


if __name__ == '__main__':
    main()
