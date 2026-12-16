"""Compare standalone LeanOx evidence and calls against Vermod's Cargo build."""
from hashlib import sha256
import json
import os
from pathlib import Path
from subprocess import check_output, run
import sys
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[1]
vermod = Path(sys.argv[1]).resolve()
target = Path(os.environ.get('CARGO_TARGET_DIR', vermod / 'target')).resolve() / 'debug'
if not (target / 'examples/artifacts').is_file():
    sys.exit(f'Build the Vermod fixtures first. Run make -C "{vermod}" test LEANOX=.deps/leanox')
cargo = Path(check_output([target / 'examples/artifacts'], text=True).strip())
cli = target / 'vermod'
build = root / '_build/default'
compiler = build / 'bin/main.exe'
adapter = root / 'tools/vermod_leanox.py'
policy = build / 'examples/verified_access'
result = root / '_build/vermod'
result.mkdir(exist_ok=True)


def compare(name, report):
    rust = cargo / name.lower() / 'report.json'
    run([cli, 'compare', rust, report], check=True)
    actual = json.loads(report.read_bytes())
    for path, digest in actual['artifacts'].items():
        if sha256((report.parent / path).read_bytes()).hexdigest() != digest:
            sys.exit(f'{name}: stale artifact {path}')
    print(f'{name} matched', flush=True)


for name in ('Quota', 'Access'):
    compare(name, policy / (name.lower() + '.report.json'))
compare('Scheduler', build / 'examples/verified_scheduler/plan.report.json')
for name in ('generic', 'steps', 'extra'):
    bundle = root if name != 'extra' else vermod / 'conformance'
    requests = vermod / 'conformance'
    if name != 'extra':
        requests /= 'requests'
    run([sys.executable, '-B', adapter, compiler, requests / (name + '.json'),
         result / (name + '.ml'), '--root', bundle], check=True)
    compare(name, result / (name + '.report.json'))

# A changed statement must fail even if the input and export hashes match.
with TemporaryDirectory() as tmp:
    report = policy / 'quota.report.json'
    changed = json.loads(report.read_bytes())
    changed['statements']['bounded']['nodes'][0] = ['const', 'Bool', []]
    other = Path(tmp) / 'mutated.json'
    other.write_text(json.dumps(changed))
    failure = run([cli, 'compare', report, other], capture_output=True)
    if not failure.returncode or b'statements' not in failure.stderr:
        sys.exit('statement mutation was not diagnosed')

fixture = policy / 'parity.jsonl'
observations = []
for host, program, reports in [
        ('oxcaml', policy / 'parity.exe', [policy / f'{n}.report.json' for n in ('quota', 'access')]),
        ('rust', target / 'examples/parity', [cargo / n / 'report.json' for n in ('quota', 'access')])]:
    output = result / f'{host}-observations.json'
    run([sys.executable, '-B', vermod / 'tools/observe.py', fixture, program, *reports,
         '--out', output], check=True)
    observations.append(json.loads(output.read_bytes())['cases'])
if observations[0] != observations[1]:
    sys.exit('OCaml and Rust observations differ')
print(f'{len(observations[0])} matching Rust and OCaml observations')
