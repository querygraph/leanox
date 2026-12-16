"""Extend an explicitly selected, previously compared pair of library trees.

Only library modules belong to a stage. Examples and clients always run
again. A stage records the two products separately, since equivalent Lean
declarations can have very different binary layouts.
"""
from hashlib import sha256
import json
from pathlib import Path
import shutil

from frontend_oracle import LIBRARY_OUTPUTS, TOOLCHAIN, stem

MANIFEST = 'compared-library.json'
PARTS = ('.lean', *LIBRARY_OUTPUTS)


def fingerprint(root, sources, module, *, copy_from=None):
    """Check the actual destination files before any compiler reads them."""
    prefix = stem(module)
    source = (sources / (prefix + '.lean')).read_bytes()
    digest = sha256()
    for side in ('ours', 'theirs'):
        for suffix in PARTS:
            relative = Path(side) / (prefix + suffix)
            path = root / relative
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
        modules[m] = fingerprint(root, sources, m)
        if m in prior and modules[m] != prior[m]:
            raise ValueError(f'{m} changed during the build')
    stage = dict(toolchain=TOOLCHAIN.read_text(), modules=modules)
    temp = root / (MANIFEST + '.tmp')
    temp.write_text(json.dumps(stage, indent=2) + '\n')
    temp.replace(root / MANIFEST)


def extend(base, root, sources, graph):
    stage = json.loads((base / MANIFEST).read_text())
    if not isinstance(stage, dict) or stage.get('toolchain') != TOOLCHAIN.read_text():
        raise ValueError(f'{base} was built with a different toolchain')
    prior = stage.get('modules')
    if not isinstance(prior, dict) or not prior or not prior.keys() <= graph.keys():
        raise ValueError(f'{base} must be a nonempty subset of this build')
    for m in prior:
        if not set(graph[m]) <= prior.keys():
            raise ValueError(f'{base} is missing dependencies of {m}')
    for m, expected in prior.items():
        if fingerprint(root, sources, m, copy_from=base) != expected:
            raise ValueError(f'{base}: {m} changed since the comparison')
    return prior
