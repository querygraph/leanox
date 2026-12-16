"""Build a verified library and the semantic report read by vermod compare."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
from subprocess import run
import sys
from tempfile import TemporaryFile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'vermod'))
from request import ROOT, load


def digest(stream):
    h = sha256()
    for block in iter(lambda: stream.read(1 << 20), b''):
        h.update(block)
    return h.hexdigest()


def file_hash(path):
    with path.open('rb') as f:
        return digest(f)


def arguments(r):
    if r['intBounds'] and r['machineNatMax'] != '4611686018427387903':
        raise ValueError('LeanOx requires the 63-bit OCaml int profile')
    if r['policy']['noAxioms']:
        yield '--no-axioms'
    for flag, names in [('--allow-axiom', r['policy']['allow']),
                        ('--int-bound', r['intBounds']),
                        ('--verified-module', r['proofs'])]:
        for name in names:
            yield flag
            yield name


def build(a):
    root = a.root.resolve()
    r = load(a.request, root)
    prelude = a.prelude.resolve() if a.prelude else None
    options = ['--oracle', '--prelude', prelude] if prelude else []
    tool = Path(shutil.which(a.tool) or a.tool).resolve(strict=True)
    fuel = 500000
    cmd = [tool, 'compile', '--module-report', '-R', root, '-j', str(a.jobs),
           '--fuel', str(fuel), *options, *arguments(r), '-o', a.output, root / r['source'], *r['exports']]
    with TemporaryFile() as export:
        run(cmd, stdout=export, check=True)
        export.seek(0)
        evidence = json.loads(export.readline())
        export_hash = digest(export)
    inputs = {'lean-toolchain': file_hash(root / 'lean-toolchain')}
    for path in map(Path, evidence.pop('files')):
        key = '@prelude' if path == prelude else path.relative_to(root).as_posix()
        inputs[key] = file_hash(path)
    if r['source'] not in inputs or (prelude and '@prelude' not in inputs):
        raise ValueError('missing compiler inputs')
    artifacts = {p.name: file_hash(p) for p in (a.output, a.output.with_suffix('.mli'))}
    report = dict(request=r, requestSha256=file_hash(a.request), inputs=inputs,
                  toolchain=r['toolchain'], exportSha256=export_hash, artifacts=artifacts,
                  options=dict(fuel=fuel, workers=a.jobs), leanoxSha256=file_hash(tool),
                  adapterSha256=file_hash(Path(__file__)), **evidence)
    a.output.with_suffix('.report.json').write_text(json.dumps(report, sort_keys=True, indent=2) + '\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('tool')
    parser.add_argument('request', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('prelude', nargs='?', type=Path)
    parser.add_argument('--root', type=Path, default=ROOT)
    parser.add_argument('-j', '--jobs', type=int, default=8)
    build(parser.parse_args())
