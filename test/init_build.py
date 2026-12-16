"""Build a module and its imports on both frontends, in dependency order.

    python3 test/init_build.py RUNNER OUT JOBS Init
    python3 test/init_build.py RUNNER OUT JOBS Std.Data.HashSet.Basic \
        Std.Data.TreeSet.Basic --installed Init --client test/data/front/StdSets.use.lean

--installed reuses a complete top-level library from the pinned toolchain.
By default every module is built from source, including Init.
--compare checks the declarations of successful builds before running clients.
--example also compiles a client with both frontends and compares its declarations.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor, FIRST_COMPLETED, wait
from graphlib import TopologicalSorter
from pathlib import Path
from subprocess import run
import sys
import time

from frontend_oracle import Frontend, Outputs

parser = ArgumentParser(description=__doc__)
parser.add_argument('runner')
parser.add_argument('out', type=Path)
parser.add_argument('jobs', type=int)
parser.add_argument('roots', nargs='+')
parser.add_argument('--installed', action='append', default=[], metavar='LIBRARY')
parser.add_argument('--client', type=Path, action='append', default=[])
parser.add_argument('--example', type=Path, action='append', default=[])
parser.add_argument('--compare', type=Path, help='compare_modules executable for checking both outputs')
args = parser.parse_args()

if args.jobs < 1:
    parser.error('jobs must be positive')
out = args.out.resolve()
for lib in args.installed:
    if not lib.isidentifier() or any(m.split('.')[0] == lib for m in args.roots):
        parser.error(f'expected an external top-level library, got {lib}')
    if any((out / d / lib).exists() or (out / d / f'{lib}.olean').exists()
           for d in ('ours', 'theirs')):
        parser.error(f'a local {lib} would shadow the installed library in {out}')

frontend = Frontend(args.runner, out / 'front')
outputs = Outputs(out)


graph = {}
pending = list(args.roots)
while pending:
    module = pending.pop()
    if module not in graph:
        deps = [m for m in frontend.imports(module) if m.split('.')[0] not in args.installed]
        graph[module] = deps
        pending.extend(deps)

examples = {}
for source in args.example:
    module = source.stem
    if not module.isidentifier() or module in graph or module in examples:
        parser.error(f'expected a fresh example module name, got {module}')
    if not source.is_file():
        parser.error(f'missing example {source}')
    examples[module] = source

order = TopologicalSorter(graph)
order.prepare()
done, failed, running = set(), set(), {}
start = time.monotonic()
with ThreadPoolExecutor(args.jobs) as pool:
    while order.is_active():
        for module in order.get_ready():
            running[pool.submit(outputs.check, frontend, module)] = module
        if not running:
            break  # All remaining modules depend on a failed import.
        finished, _ = wait(running, return_when=FIRST_COMPLETED)
        for future in finished:
            m = running.pop(future)
            try:
                lean_s, ox_s = future.result()
            except AssertionError as error:
                failed.add(m)
                print(f'{m} DIFFERENT\n{str(error)[:2000]}', flush=True)
            else:
                order.done(m)
                done.add(m)
                print(f'{m} lean {lean_s:.1f}s leanox {ox_s:.1f}s same', flush=True)

print(f'{len(done)} of {len(graph)} modules matched Lean compiler output, {len(failed)} different, '
      f'{time.monotonic() - start:.0f}s on {args.jobs} processes', flush=True)
if len(done) != len(graph):
    sys.exit(1)


def compare_modules(names):
    if args.compare and names:
        run([args.compare, str(args.jobs), outputs.theirs, outputs.ours],
            input=''.join(m + '\n' for m in sorted(names)), text=True, check=True)


compare_modules(done)
for client in args.client:
    print(outputs.client(client), end='')

# Compare the proof terms produced by the two tactic executions as
# well as checking that stock Lean can use either dependency tree.
for module, source in examples.items():
    print(outputs.client(source), end='')
    outputs.check(frontend, module, source=source)
compare_modules(examples)
