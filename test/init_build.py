"""Build a module and its imports on both frontends, in dependency order.

    python3 test/init_build.py RUNNER OUT JOBS Init
    python3 test/init_build.py RUNNER OUT JOBS Std.Data.HashSet.Basic \
        Std.Data.TreeSet.Basic --installed Init --client test/data/front/StdSets.use.lean

--installed reuses a complete top-level library from the pinned toolchain.
By default every module is built from source, including Init.
--compare checks the declarations of successful builds before running clients.
--example also compiles a client with both frontends and compares its declarations.
After a full Lean build the examples use the newly compared frontend IR.
--client runs stock Lean on both trees and may import compiled examples.
--compiler-stage DIR uses a compared Lean closure as the compiler, rebuilding every module.
--extend DIR copies a compared library prefix and checks all declarations again.
--checkpoint MINUTES: a third-party build (--sources) compares what it has built this
often and records every matching module whose local imports also match, so a stopped
or failed run resumes with --extend. Differing modules and their dependents are left out.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor, FIRST_COMPLETED, wait
from pathlib import Path
import sys
import time

import bootstrap_stage
import lake_cache
import lake_cli
import lake_codegen
from bootstrap_queue import BuildQueue
from frontend_oracle import CompileFailure, Frontend, Outputs, check_inventory, source_path

parser = ArgumentParser(description=__doc__)
parser.add_argument('runner')
parser.add_argument('out', type=Path)
parser.add_argument('jobs', type=int)
parser.add_argument('roots', nargs='+')
parser.add_argument('--sources', type=Path, metavar='DIR',
                    help='source tree for third-party modules using installed Lean libraries')
parser.add_argument('--lean-option', nargs=2, action='append', default=[],
                    metavar=('LIBRARY', 'NAME=VALUE'), help='set a Lean option for both compilers')
parser.add_argument('--check-inventory', action='store_true',
                    help='require every .olean module in the pinned toolchain')
parser.add_argument('--installed', action='append', default=[], metavar='LIBRARY')
parser.add_argument('--client', type=Path, action='append', default=[])
parser.add_argument('--example', type=Path, action='append', default=[])
parser.add_argument('--audit-partial', type=Path, metavar='CHECKER',
                    help='import and kernel-check completed branches after a failed comparison build')
parser.add_argument('--compare', type=Path, help='compare_modules executable for checking both outputs')
parser.add_argument('--compiler-stage', type=Path, metavar='DIR', help='compared Lean frontend IR')
parser.add_argument('--input-dir', type=Path, action='append', default=[],
                    help='fingerprint a shared resource directory for stage reuse')
parser.add_argument('--extend', type=Path, metavar='DIR', help='previous full-source comparison')
parser.add_argument('--checkpoint', type=float, default=30, metavar='MINUTES',
                    help='record the compared prefix of a --sources build this often (0: at the end only)')
args = parser.parse_args()

if args.audit_partial and not args.compare:
    parser.error('--audit-partial requires --compare')
if args.jobs < 1:
    parser.error('jobs must be positive')
out = args.out.resolve()
if args.compiler_stage:
    if not args.compare or args.installed or args.extend:
        parser.error('--compiler-stage requires --compare without --installed or --extend')
    base = args.compiler_stage.resolve()
    if base == out or base in out.parents or out in base.parents:
        parser.error('compiler stage and output must be separate directories')
if args.extend:
    if not args.compare or (args.installed and not args.sources):
        parser.error('--extend requires --compare and a full source build or --sources')
    if args.extend.resolve() == out:
        parser.error('the previous stage and the output must be different directories')
for lib in args.installed:
    if not lib.isidentifier() or any(m.split('.')[0] == lib for m in args.roots):
        parser.error(f'expected an external top-level library, got {lib}')
    if any((out / d / lib).exists() or (out / d / f'{lib}.olean').exists()
           for d in ('ours', 'theirs')):
        parser.error(f'a local {lib} would shadow the installed library in {out}')

frontend = Frontend(args.runner, installed_imports=bool(args.installed))
if args.sources:
    if not args.installed or args.check_inventory:
        parser.error('--sources requires --installed and excludes --check-inventory')
    frontend.sources = args.sources.resolve()
options = {}
for lib, option in args.lean_option:
    if not lib.isidentifier() or '=' not in option:
        parser.error('expected --lean-option LIBRARY NAME=VALUE')
    options.setdefault(lib, []).append(option)
outputs = Outputs(out)

try:
    graph = bootstrap_stage.import_graph(frontend.sources, args.roots, args.installed, jobs=args.jobs)
    if args.check_inventory:
        check_inventory(frontend.installed, graph)
except (OSError, ValueError) as error:
    parser.error(f'cannot plan source build: {error}')

compiler_ir = None
if args.compiler_stage:
    try:
        compiler_ir = bootstrap_stage.checked_compiler(base, frontend, args.compare, args.jobs)
    except (OSError, ValueError) as error:
        parser.error(f'cannot load compiler from {base}: {error}')
    print(f'Rebuilding {len(graph)} modules with compiler IR from {compiler_ir}', flush=True)

examples = {}
for source in args.example:
    module = source.stem
    if not module.isidentifier() or module in graph or module in examples:
        parser.error(f'expected a fresh example module name, got {module}')
    if not source.is_file():
        parser.error(f'missing example {source}')
    examples[module] = source

def stage_inputs():
    return bootstrap_stage.stage_inputs(args.installed, options, args.input_dir)


(out / bootstrap_stage.MANIFEST).unlink(missing_ok=True)
inputs = stage_inputs()
prior = {}
if args.extend:
    try:
        prior = bootstrap_stage.extend(args.extend, out, frontend.sources, graph, inputs=inputs)
    except (OSError, ValueError) as error:
        parser.error(f'cannot extend {args.extend}: {error}')
    print(f'{len(prior)} modules reused from {args.extend}', flush=True)

# External and previously compared imports stay in the header check
# but have no build job.
pending = graph.keys() - prior
imports = {m: [d for d in header.imports if d in pending]
           for m, header in graph.items() if m in pending}
sizes = {m: (frontend.sources / source_path(m)).stat().st_size for m in pending}
queue = BuildQueue(imports, sizes)
done, failed, running = set(), set(), {}
start = time.monotonic()

# A third-party build may publish any compared, dependency-closed subset.
# Full toolchain stages still require every requested module to succeed.
partial = bool(args.compare and args.sources)
compared, different, fingerprints = set(prior), set(), dict(prior)


def record_compared(modules):
    """Compare modules not compared yet; record the matching closed subset."""
    fresh = set(modules) - compared - different
    bad = outputs.compare_modules(args.compare, args.jobs, fresh, headers=graph, tolerate=True)
    bad |= bootstrap_stage.compare_ir(out, args.compare, args.jobs, fresh - bad, tolerate=True)
    different.update(bad)
    compared.update(fresh - bad)
    keep = bootstrap_stage.closed(graph, compared)
    if inputs != stage_inputs():
        raise ValueError('external inputs changed during the build')
    bootstrap_stage.record(out, frontend.sources, {m: graph[m] for m in keep}, prior,
                           inputs=inputs, known=fingerprints)
    print(f'Recorded {len(keep)} compared modules; {len(different)} differ', flush=True)


last_checkpoint = start
with ThreadPoolExecutor(args.jobs) as pool:
    while True:
        for module in queue.take(args.jobs - len(running)):
            flags = options.get(module.partition('.')[0], ())
            task = pool.submit(outputs.check, frontend, module, compiler_ir=compiler_ir, options=flags)
            running[task] = module
        if not running:
            break  # All remaining modules depend on a failed import.
        finished, _ = wait(running, return_when=FIRST_COMPLETED)
        for future in finished:
            m = running.pop(future)
            try:
                lean_s, ox_s = future.result()
            except (CompileFailure, AssertionError) as error:
                failed.add(m)
                kind = 'FAILED' if isinstance(error, CompileFailure) else 'DIFFERENT'
                print(f'{m} {kind}\n{str(error)[:2000]}', flush=True)
            else:
                queue.done(m)
                done.add(m)
                print(f'{m} lean {lean_s:.1f}s leanox {ox_s:.1f}s same', flush=True)
        if partial and args.checkpoint > 0 and time.monotonic() - last_checkpoint > 60 * args.checkpoint:
            record_compared(done)
            last_checkpoint = time.monotonic()

print(f'{len(done)} of {len(pending)} modules matched Lean compiler output, {len(failed)} failed, '
      f'{time.monotonic() - start:.0f}s on {args.jobs} processes', flush=True)
# A failed branch can coexist with silent differences on another branch.
# Only successful jobs release dependents, so this subset is closed under
# local imports. Never compare stale artifacts from blocked or failed jobs.
completed = graph.keys() if done == pending else done.union(prior)
if partial and completed:
    # Check reused modules again, then record whatever still matches.
    compared -= set(prior)
    record_compared(completed)
    if different:
        print(f'{len(different)} modules differ: {", ".join(sorted(different)[:20])}', flush=True)
    completed = bootstrap_stage.closed(graph, compared)
elif args.compare and completed:
    outputs.compare_modules(args.compare, args.jobs, completed, headers=graph)
    bootstrap_stage.compare_ir(out, args.compare, args.jobs, completed)
if (done != pending or different) and completed and args.audit_partial:
    try:
        bootstrap_stage.audit_partial(graph, completed, outputs, args.audit_partial,
                                      frontend.installed, args.jobs)
    except BaseException:
        # Publish no stage that failed its audit.
        (out / bootstrap_stage.MANIFEST).unlink(missing_ok=True)
        raise
if args.compare and not partial and completed and not args.installed and done == pending:
    if inputs != stage_inputs():
        raise ValueError('external inputs changed during the build')
    bootstrap_stage.record(out, frontend.sources, {m: graph[m] for m in completed}, prior, inputs=inputs)
if done != pending or different:
    sys.exit(1)

# Exercise the same source as a stock client and as a compiled module.
# Loading the new compiler requires the entire Lean initialization tree.
# Only switch after both builds agree, including the imported proofs.
if args.compare and not args.installed and 'Lean' in graph:
    compiler_ir = outputs.ours
    print('Compiling examples with the rebuilt Lean IR', flush=True)
for module, source in examples.items():
    print(outputs.client(source), end='')
    outputs.check(frontend, module, source=source, compiler_ir=compiler_ir)
if args.compare and examples:
    outputs.compare_modules(args.compare, args.jobs, examples)

for client in args.client:
    print(outputs.client(client), end='')

if args.compare and not args.installed and 'LakeMain' in graph:
    lake_cli.check(args.runner, outputs.ours)
    lake_cache.check(args.runner, outputs.ours)
    if 'LeanIR' in graph:
        lake_codegen.check(Path(args.runner), args.compare, outputs.ours)
