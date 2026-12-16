"""Small synthetic library stages. No Lean installation required."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from bootstrap_stage import MANIFEST, PARTS, extend, record


class Stage(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base, self.out, self.src = (Path(tmp.name) / x for x in ('previous', 'out', 'src'))
        self.src.mkdir()
        (self.src / 'A.lean').write_text('module')
        for side in ('ours', 'theirs'):
            d = self.base / side
            d.mkdir(parents=True)
            for suffix in PARTS:
                (d / ('A' + suffix)).write_text('module' if suffix == '.lean' else side + suffix)
            (d / 'Example.olean').write_text('unrelated')
        record(self.base, self.src, {'A': []}, {})

    def reuse(self):
        return extend(self.base, self.out, self.src, {'A': [], 'B': ['A']})

    def test_copy_only_library(self):
        prior = self.reuse()
        self.assertEqual(set(prior), {'A'})
        for side in ('ours', 'theirs'):
            d = self.out / side
            self.assertFalse((d / 'Example.olean').exists())
            self.assertEqual((d / 'A.ir').read_text(), side + '.ir')
        (self.out / 'ours/A.ir').write_text('changed')
        with self.assertRaisesRegex(ValueError, 'during the build'):
            record(self.out, self.src, {'A': []}, prior)
        self.assertFalse((self.out / MANIFEST).exists())
        self.assertEqual((self.base / 'ours/A.ir').read_text(), 'ours.ir')

    def test_edited_or_missing_product(self):
        (self.base / 'theirs/A.olean.private').write_text('different')
        with self.assertRaisesRegex(ValueError, 'changed'):
            self.reuse()
        (self.base / 'ours/A.ir.sig').unlink()
        with self.assertRaises(FileNotFoundError):
            self.reuse()

    def test_source(self):
        (self.src / 'A.lean').write_text('new')
        with self.assertRaisesRegex(ValueError, 'pinned source'):
            self.reuse()

    def test_dependencies(self):
        for graph in ({'B': []}, {'B': [], 'A': ['B']}):
            with self.assertRaises(ValueError):
                extend(self.base, self.out, self.src, graph)
        self.assertFalse(self.out.exists())

    def test_toolchain(self):
        path = self.base / MANIFEST
        path.write_text(json.dumps(dict(json.loads(path.read_text()), toolchain='other')))
        with self.assertRaisesRegex(ValueError, 'toolchain'):
            self.reuse()


if __name__ == '__main__':
    unittest.main()
