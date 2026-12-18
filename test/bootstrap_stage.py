"""Extend an explicitly selected, previously compared pair of library trees.

Only library modules belong to a stage. Examples and clients always run
again. A stage records the two products separately, since equivalent Lean
declarations can have very different binary layouts.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

from frontend_oracle import HERE, LIBRARY_OUTPUTS, TOOLCHAIN, Header, compare, run_comparator, source_path, stem

SCANNER = HERE.parent / '_build/default/tools/check_headers.exe'
MANIFEST = 'compared-library.json'
PARTS = ('.lean', *LIBRARY_OUTPUTS)


def import_graph(sources, roots, installed=(), *, jobs, scanner=SCANNER):
    """Parse each new frontier in parallel, retaining meta and external edges."""
    graph = {}
    pending = set(roots)
    while pending:
        modules = sorted(pending)
        pending.clear()
        paths = ''.join(source_path(m) + '\n' for m in modules)
        result = run([scanner, str(jobs), '--deps-json'], cwd=sources, text=True,
                     input=paths, stdout=PIPE, check=True)
        rows = json.loads(result.stdout)['imports']
        if len(rows) != len(modules):
            raise ValueError(f'got {len(rows)} headers for {len(modules)} modules')
        for module, row in zip(modules, rows):
            if row['errors']:
                raise ValueError(module + ': ' + '\n'.join(row['errors']))
            # Keep external edges for the comparison with the .olean header.
            header = row['result']
            deps = tuple(dep['module'] for dep in header['imports'])
            graph[module] = Header(deps, header['isModule'])
            pending.update(m for m in deps if m.partition('.')[0] not in installed)
        pending.difference_update(graph)
    return graph


def completed_roots(graph, completed):
    """Cover every successful module once through its maximal importers."""
    dependencies = {d for m in completed for d in graph[m].imports if d in graph}
    missing = dependencies - completed
    if missing:
        raise ValueError(f'incomplete local dependencies: {sorted(missing)}')
    return sorted(completed - dependencies)


def audit_partial(graph, completed, outputs, checker, installed, jobs):
    """Exercise extension readers and replay the union of the successful branches."""
    roots = completed_roots(graph, completed)
    print(f'Checking {len(completed)} completed modules through {len(roots)} roots', flush=True)
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        shutil.copy(TOOLCHAIN, work)
        source = work / 'ImportBatch.lean'
        source.write_text(''.join(f'import {m}\n' for m in roots))

        def load(library):
            result = run(['lean', '-o', 'ImportBatch.olean', source.name], cwd=work,
                         env=dict(os.environ, LEAN_PATH=str(library.resolve())),
                         stdout=PIPE, text=True)
            if result.returncode:
                raise ValueError(f'failed to import from {library}\n{result.stdout}')
            return result.stdout

        # Replay the batch compiled against our tree, including private dependencies.
        compare(load(outputs.theirs), load(outputs.ours))
        run([checker, 'check', '-j', str(jobs), '-I', outputs.ours, '-I', installed,
             work / 'ImportBatch.olean'], env=dict(os.environ, LEANOX_CACHE='off'), check=True)


def fingerprint(root, sources, module, header, *, copy_from=None):
    """Check the actual destination files before any compiler reads them."""
    prefix = stem(module)
    source = (sources / source_path(module)).read_bytes()
    digest = sha256()
    for side in ('ours', 'theirs'):
        for suffix in PARTS:
            relative = Path(side) / (prefix + suffix)
            path = root / relative
            # Files without a module header embed everything in the .olean.
            # Never let a missing companion downgrade an ordinary module.
            if not header.is_module and suffix not in ('.lean', '.olean'):
                if path.exists() or (copy_from is not None and (copy_from / relative).exists()):
                    raise ValueError(f'unexpected companion for {module}: {relative}')
                continue
            if copy_from is not None:
                path.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(copy_from / relative, path)
            data = path.read_bytes()
            if suffix == '.lean' and data != source:
                raise ValueError(f'{path} differs from the pinned source')
            if not data:
                raise ValueError(f'empty library file: {path}')
            digest.update(sha256(data).digest())
    return digest.hexdigest()


def stage_inputs(installed=(), options=None, directories=()):
    """Pin the external inputs shared by both compilers, independent of checkout paths."""
    resources = []
    for directory in directories:
        directory = directory.resolve(strict=True)
        if not directory.is_dir():
            raise ValueError(f'expected a resource directory: {directory}')
        resources.append({str(p.relative_to(directory)): sha256(p.read_bytes()).hexdigest()
                          for p in sorted(directory.rglob('*')) if p.is_file()})
    if installed or options or resources:
        return dict(installed=sorted(installed), options=options or {}, resources=resources)
    return None


def record(root, sources, graph, prior, *, inputs=None, known=None):
    """Publish only after both compilers and the declaration comparison pass.
    known holds fingerprints taken earlier in this build; it gains the new ones."""
    modules = {}
    known = {} if known is None else known
    for m in sorted(graph):
        if m not in known:
            known[m] = fingerprint(root, sources, m, graph[m])
        modules[m] = known[m]
        if m in prior and modules[m] != prior[m]:
            raise ValueError(f'{m} changed during the build')
    stage = dict(toolchain=TOOLCHAIN.read_text(), modules=modules)
    if inputs is not None:
        stage['inputs'] = inputs
    temp = root / (MANIFEST + '.tmp')
    temp.write_text(json.dumps(stage, indent=2) + '\n')
    temp.replace(root / MANIFEST)


def manifest(base, *, inputs=None):
    stage = json.loads((base / MANIFEST).read_text())
    if not isinstance(stage, dict) or stage.get('toolchain') != TOOLCHAIN.read_text():
        raise ValueError(f'{base} was built with a different toolchain')
    if stage.get('inputs') != inputs:
        raise ValueError(f'{base} was built with different external libraries, options or resources')
    prior = stage.get('modules')
    if not isinstance(prior, dict) or not prior:
        raise ValueError(f'{base} has no compared modules')
    return prior


def verify(base, sources, graph, prior, *, destination=None):
    root, source = (base, None) if destination is None else (destination, base)
    for m, expected in prior.items():
        actual = fingerprint(root, sources, m, graph[m], copy_from=source)
        if actual != expected:
            raise ValueError(f'{base}: {m} changed since the comparison')


def compiler(base, sources, lean_graph):
    """Keep the compiler tree exact even for callers that link every companion."""
    prior = manifest(base)
    if 'Lean' not in lean_graph or prior.keys() != lean_graph.keys():
        raise ValueError(f'{base} must contain exactly the Lean import closure')
    library = base / 'ours'
    expected = {library / (stem(m) + '.ir') for m, h in lean_graph.items() if h.is_module}
    for path in library.rglob('*.ir'):
        if path not in expected:
            raise ValueError(f'uncompared compiler IR: {path}')
    verify(base, sources, lean_graph, prior)
    return library


def compare_ir(root, comparator, jobs, names, *, tolerate=False):
    """Compare companion and embedded declarations before executing either."""
    return run_comparator([comparator, str(jobs), root / 'theirs', root / 'ours', '--ir'],
                          sorted(names), names, tolerate=tolerate)


def closed(graph, modules):
    """The largest subset of modules whose local imports are all in it."""
    kept = set(modules)
    while True:
        drop = {m for m in kept if any(d in graph and d not in kept for d in graph[m].imports)}
        if not drop:
            return kept
        kept -= drop


def checked_compiler(base, frontend, comparator, jobs):
    graph = import_graph(frontend.sources, ['Lean'], jobs=jobs)
    library = compiler(base, frontend.sources, graph)
    # Older manifests fingerprint both products but compare only the .olean files.
    compare_ir(base, comparator, jobs, graph)
    return library


def extend(base, root, sources, graph, *, inputs=None):
    prior = manifest(base, inputs=inputs)
    installed = set(inputs['installed']) if inputs else set()
    if not prior.keys() <= graph.keys():
        raise ValueError(f'{base} must be a nonempty subset of this build')
    for m in prior:
        if any(d not in prior and d.partition('.')[0] not in installed for d in graph[m].imports):
            raise ValueError(f'{base} is missing dependencies of {m}')
    verify(base, sources, graph, prior, destination=root)
    return prior
