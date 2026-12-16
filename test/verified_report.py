"""Verify the standalone evidence without depending on Rust or a second checkout."""
from hashlib import sha256
import json
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[1]
build = root / '_build/default'
examples = build / 'examples'
compiler = build / 'bin/main.exe'
adapter = root / 'tools/vermod_leanox.py'


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def check(module, directory, stem, prelude=None):
    request = root / 'vermod/requests' / (module + '.json')
    spec = json.loads(request.read_bytes())
    evidence = json.loads((directory / (stem + '.report.json')).read_bytes())
    assert evidence['request'] == spec and evidence['requestSha256'] == digest(request)
    assert evidence['leanoxSha256'] == digest(compiler)
    assert evidence['adapterSha256'] == digest(adapter)
    expected = {p: digest(root / p) for p in (spec['source'], 'lean-toolchain')}
    if prelude:
        expected['@prelude'] = digest(prelude)
    assert evidence['inputs'] == expected
    assert evidence['assumptions'] == (['Quot.sound', 'propext'] if prelude else [])
    assert evidence['boundPositions'] == ({'grant': 1} if module == 'Quota' else {})
    assert [e['name'] for e in evidence['schema']['entries']] == spec['exports']
    assert set(evidence['statements']) == set(
        spec['exports'] + spec['proofs'] + spec['intBounds'] + evidence['assumptions'])
    assert evidence['artifacts'] == {stem + ext: digest(directory / (stem + ext))
                                     for ext in ('.ml', '.mli')}
    with TemporaryDirectory() as tmp:
        output = Path(tmp) / (stem + '.ml')
        run([sys.executable, '-B', adapter, compiler, request, output,
             *([prelude] if prelude else []), '-j', '1'], check=True)
        single = json.loads(output.with_suffix('.report.json').read_bytes())
        assert single['options']['workers'] == 1 and evidence['options']['workers'] == 8
        single['options']['workers'] = 8
        assert single == evidence, module
    print(f'{module} reports and generated files agree at one and eight workers')


for name in ('Quota', 'Access'):
    check(name, examples / 'verified_access', name.lower())
scheduler = examples / 'verified_scheduler'
check('Scheduler', scheduler, 'plan', scheduler / 'scheduler.ndjson')
