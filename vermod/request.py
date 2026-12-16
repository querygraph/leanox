"""Validate a v1 build request before invoking either host adapter."""
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
FIELDS = {'version', 'toolchain', 'source', 'exports', 'proofs', 'intBounds',
          'policy', 'machineNatMax'}


def unique(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError('duplicate JSON key')
    return obj


def names(values):
    if not isinstance(values, list) or not all(
            isinstance(v, str) and all(s.isidentifier() for s in v.split('.'))
            for v in values):
        raise ValueError('expected an array of qualified identifiers')
    if len(set(values)) != len(values):
        raise ValueError('duplicate declaration')


def validate(r, root):
    if (not isinstance(r, dict) or r.keys() != FIELDS or
            type(r['version']) is not int or r['version'] != 1):
        raise ValueError('expected exactly the version 1 fields')
    if r['toolchain'] != (root / 'lean-toolchain').read_text().strip():
        raise ValueError('Lean toolchain mismatch')
    src = r['source']
    if (not isinstance(src, str) or not src.endswith('.lean') or
            not all(s.isidentifier() for s in src[:-5].split('/')) or
            not (root / src).resolve().is_relative_to(root.resolve()) or
            not (root / src).is_file()):
        raise ValueError('invalid or missing Lean source')
    for key in ('exports', 'proofs', 'intBounds'):
        names(r[key])
    names(r['exports'] + r['proofs'] + r['intBounds'])
    if not r['exports'] or not (r['proofs'] or r['intBounds']):
        raise ValueError('expected exports and required theorems')
    policy = r['policy']
    if not isinstance(policy, dict) or policy.keys() != {'noAxioms', 'allow'}:
        raise ValueError('missing or unknown policy field')
    names(policy['allow'])
    if policy['noAxioms'] is not (not policy['allow']):
        raise ValueError('choose noAxioms or a nonempty allow list')
    limit = r['machineNatMax']
    if r['intBounds']:
        if not isinstance(limit, str) or not re.fullmatch('0|[1-9][0-9]*', limit):
            raise ValueError('expected canonical decimal machineNatMax')
    elif limit is not None:
        raise ValueError('machineNatMax requires an integer bound')
    return r


def load(path, root=ROOT):
    return validate(json.loads(path.read_bytes(), object_pairs_hook=unique), root)


def fingerprint(path, root=ROOT):
    """Direct inputs only. A backend must still report its import closure."""
    request = load(path, root)
    def sha(file):
        return hashlib.sha256(file.read_bytes()).hexdigest()
    return {'request': sha(path), 'source': sha(root / request['source']),
            'toolchain': sha(root / 'lean-toolchain')}


if __name__ == '__main__':
    paths = list(map(Path, sys.argv[1:])) or sorted((ROOT / 'vermod/requests').glob('*.json'))
    if not paths:
        sys.exit('no requests')
    for path in paths:
        print(json.dumps({'module': path.stem, **fingerprint(path)}, sort_keys=True))
