import json
from pathlib import Path
import unittest

from request import ROOT, load, unique, validate


class RequestTest(unittest.TestCase):
    def test_examples(self):
        for module in ('Quota', 'Access', 'Scheduler'):
            r = load(ROOT / 'vermod/requests' / (module + '.json'))
            self.assertEqual(Path(r['source']).stem, module)

    def test_reject(self):
        quota = load(ROOT / 'vermod/requests/Quota.json')
        for change in [
            dict(version=True), dict(version=2), dict(source='../Quota.lean'),
            dict(source='Missing.lean'), dict(exports=[]), dict(toolchain='other'),
            dict(proofs=[], intBounds=[]), dict(proofs=['bounded']),
            dict(proofs=['x', 'x']), dict(exports=['--trust']),
            dict(machineNatMax='01'), dict(machineNatMax=1), dict(typo=1),
            dict(policy=dict(noAxioms=False, allow=[])),
            dict(policy=dict(noAxioms=True, allow=['extra'])),
        ]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                validate(quota | change, ROOT)
        with self.assertRaises(ValueError):
            json.loads('{"version":2,"version":1}', object_pairs_hook=unique)


if __name__ == '__main__':
    unittest.main()
