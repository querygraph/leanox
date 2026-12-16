"""Extend an explicitly selected, previously compared pair of library trees.

Only library modules belong to a stage. Examples and clients always run
again. A stage records the two products separately, since equivalent Lean
declarations can have very different binary layouts.
"""
from hashlib import sha256
import json
from pathlib import Path
import shutil
from subprocess import run

from frontend_oracle import LIBRARY_OUTPUTS, TOOLCHAIN, source_path, stem

MANIFEST = 'compared-library.json'
PARTS = ('.lean', *LIBRARY_OUTPUTS)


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


def record(root, sources, graph, prior):
    """Publish only after both compilers and the declaration comparison pass."""
    modules = {}
    for m in sorted(graph):
        modules[m] = fingerprint(root, sources, m, graph[m])
        if m in prior and modules[m] != prior[m]:
            raise ValueError(f'{m} changed during the build')
    stage = dict(toolchain=TOOLCHAIN.read_text(), modules=modules)
    temp = root / (MANIFEST + '.tmp')
    temp.write_text(json.dumps(stage, indent=2) + '\n')
    temp.replace(root / MANIFEST)


def manifest(base):
    stage = json.loads((base / MANIFEST).read_text())
    if not isinstance(stage, dict) or stage.get('toolchain') != TOOLCHAIN.read_text():
        raise ValueError(f'{base} was built with a different toolchain')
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
    """The IR linker scans a directory recursively, including unrelated files."""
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


def compare_ir(root, comparator, jobs, names):
    """Compare the decoded companion inputs before using them as executable IR."""
    lines = ''.join(name + '\n' for name in sorted(names))
    if lines:
        run([comparator, str(jobs), root / 'theirs', root / 'ours', '--ir'],
            input=lines, text=True, check=True)


def compare_library_ir(root, comparator, jobs, graph):
    compare_ir(root, comparator, jobs, (m for m, h in graph.items() if h.is_module))


def checked_compiler(base, frontend, comparator, jobs):
    graph = frontend.import_graph(['Lean'])
    library = compiler(base, frontend.sources, graph)
    # Older manifests fingerprint both products but compare only the .olean files.
    compare_library_ir(base, comparator, jobs, graph)
    return library


def extend(base, root, sources, graph):
    prior = manifest(base)
    if not prior.keys() <= graph.keys():
        raise ValueError(f'{base} must be a nonempty subset of this build')
    for m in prior:
        if not set(graph[m].imports) <= prior.keys():
            raise ValueError(f'{base} is missing dependencies of {m}')
    verify(base, sources, graph, prior, destination=root)
    return prior
