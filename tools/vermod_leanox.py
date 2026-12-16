"""Translate a validated Vermod request to one LeanOx compiler invocation."""
from pathlib import Path
from subprocess import run
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'vermod'))
from request import ROOT, load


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


if __name__ == '__main__':
    tool, request, output, *prelude = sys.argv[1:]
    r = load(Path(request))
    if len(prelude) > 1:
        sys.exit('expected at most one prelude')
    options = ['--oracle', '--prelude', *prelude] if prelude else []
    run([tool, 'compile', *options, *arguments(r), '-o', output,
         ROOT / r['source'], *r['exports']], check=True)
