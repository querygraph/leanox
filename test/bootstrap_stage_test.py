"""Small synthetic library stages. No Lean installation required."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from subprocess import CalledProcessError
import sys

from frontend_oracle import Header, check_inventory, run_comparator
from bootstrap_stage import MANIFEST, PARTS, closed, compiler, completed_roots, extend, record, stage_inputs


class PartialBuild(unittest.TestCase):
    graph = {'A': Header(('Init',)), 'B': Header(('A',)), 'C': Header(('A',)),
             'Failed': Header(('B',)), 'Blocked': Header(('Failed', 'C'))}

    def test_shared_dependency_and_external_import(self):
        self.assertEqual(completed_roots(self.graph, {'A', 'B', 'C'}), ['B', 'C'])

    def test_missing_local_import(self):
        with self.assertRaisesRegex(ValueError, 'dependencies.*A'):
            completed_roots(self.graph, {'B'})

    def test_checkpoint_drops_dependents_of_differences(self):
        # B differs: Failed builds on it and Blocked on Failed, so only A and C remain.
        self.assertEqual(closed(self.graph, {'A', 'C', 'Failed', 'Blocked'}), {'A', 'C'})
        self.assertEqual(closed(self.graph, set(self.graph)), set(self.graph))

    def test_tolerant_comparison_names_differences(self):
        script = ("import sys; sys.stdin.read(); print('B: full view, f differs', file=sys.stderr); "
                  "print('3 modules compared, 1 different'); sys.exit(1)")
        command = [sys.executable, '-c', script]
        self.assertEqual(run_comparator(command, ['A', 'B', 'C'], {'A', 'B', 'C'}, tolerate=True), {'B'})
        with self.assertRaises(CalledProcessError):
            run_comparator(command, ['A', 'B', 'C'], {'A', 'B', 'C'})
        # A failure that names no module is not a difference.
        broken = [sys.executable, '-c', 'import sys; sys.stdin.read(); sys.exit(2)']
        with self.assertRaises(CalledProcessError):
            run_comparator(broken, ['A'], {'A'}, tolerate=True)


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
        record(self.base, self.src, {'A': Header()}, {})

    def reuse(self):
        return extend(self.base, self.out, self.src, {'A': Header(), 'B': Header(('A',))})

    def test_copy_only_library(self):
        prior = self.reuse()
        self.assertEqual(set(prior), {'A'})
        for side in ('ours', 'theirs'):
            d = self.out / side
            self.assertFalse((d / 'Example.olean').exists())
            self.assertEqual((d / 'A.ir').read_text(), side + '.ir')
        (self.out / 'ours/A.ir').write_text('changed')
        with self.assertRaisesRegex(ValueError, 'during the build'):
            record(self.out, self.src, {'A': Header()}, prior)
        self.assertFalse((self.out / MANIFEST).exists())
        self.assertEqual((self.base / 'ours/A.ir').read_text(), 'ours.ir')

    def test_external_stage(self):
        graph = {'A': Header(('Init.Prelude',))}
        assets = self.src / 'widget'
        assets.mkdir()
        script = assets / 'main.js'
        script.write_text('one')
        flags = {'A': ['autoImplicit=false']}
        inputs = stage_inputs(['Init'], flags, [assets])
        record(self.base, self.src, graph, {}, inputs=inputs)
        script.write_text('two')
        for changed in (None, stage_inputs(['Init'], flags, [assets]),
                        dict(inputs, installed=['Std']), dict(inputs, options={})):
            with self.assertRaisesRegex(ValueError, 'different external'):
                extend(self.base, self.out, self.src, graph, inputs=changed)
        script.write_text('one')
        prior = extend(self.base, self.out, self.src, graph,
                       inputs=stage_inputs(['Init'], flags, [assets]))
        self.assertEqual(set(prior), {'A'})

    def test_external_stage_requires_local_dependencies(self):
        graph = {'A': Header(('Init', 'Library.B')), 'Library.B': Header()}
        inputs = stage_inputs(['Init'])
        record(self.base, self.src, {'A': graph['A']}, {}, inputs=inputs)
        with self.assertRaisesRegex(ValueError, 'missing dependencies'):
            extend(self.base, self.out, self.src, graph, inputs=inputs)

    def test_lake_layout(self):
        # Source roots differ, while compiled modules keep their Lean names.
        src = self.src / 'lake/Lake'
        src.mkdir(parents=True)
        (src / 'Version.lean').write_text('module')
        for side in ('ours', 'theirs'):
            d = self.base / side / 'Lake'
            d.mkdir()
            for suffix in PARTS:
                (d / ('Version' + suffix)).write_text('module' if suffix == '.lean' else side + suffix)
        graph = {'Lake.Version': Header()}
        record(self.base, self.src, graph, {})
        extend(self.base, self.out, self.src, graph)
        self.assertEqual((self.out / 'ours/Lake/Version.ir').read_text(), 'ours.ir')

    def test_single_file_output(self):
        graph = {'Tool': Header(is_module=False)}
        (self.src / 'Tool.lean').write_text('import Init')
        for side in ('ours', 'theirs'):
            d = self.base / side
            (d / 'Tool.lean').write_text('import Init')
            (d / 'Tool.olean').write_text(side)
        record(self.base, self.src, graph, {})
        extend(self.base, self.out, self.src, graph)
        self.assertEqual((self.out / 'ours/Tool.olean').read_text(), 'ours')
        for root in (self.base, self.out):
            stale = root / 'ours/Tool.ir'
            stale.write_text('stale')
            with self.assertRaisesRegex(ValueError, 'unexpected companion'):
                extend(self.base, self.out, self.src, graph)
            stale.unlink()
        (self.base / 'theirs/Tool.olean').write_text('changed')
        with self.assertRaisesRegex(ValueError, 'changed'):
            extend(self.base, self.out, self.src, graph)

    def test_inventory(self):
        library = self.base / 'installed'
        (library / 'Lake').mkdir(parents=True)
        (library / 'Lake/All.olean').touch()
        (library / 'Lake/All.olean.private').touch()
        check_inventory(library, {'Lake.All': Header()})
        with self.assertRaisesRegex(ValueError, 'missing sources.*Lake.All'):
            check_inventory(library, {})
        with self.assertRaisesRegex(ValueError, 'uninstalled sources.*Extra'):
            check_inventory(library, {'Lake.All': Header(), 'Extra': Header()})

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
        for graph in ({'B': Header()}, {'B': Header(), 'A': Header(('B',))}):
            with self.assertRaises(ValueError):
                extend(self.base, self.out, self.src, graph)
        self.assertFalse(self.out.exists())

    def test_compiler_requires_complete_library(self):
        with self.assertRaisesRegex(ValueError, 'Lean import closure'):
            compiler(self.base, self.src, {'A': Header(), 'Lean': Header(('A',))})

    def test_compiler_checks_exact_ir_tree(self):
        graph = {'Lean': Header(('A',)), 'A': Header()}
        (self.src / 'Lean.lean').write_text('module')
        for side in ('ours', 'theirs'):
            for suffix in PARTS:
                path = self.base / side / ('Lean' + suffix)
                path.write_text('module' if suffix == '.lean' else side + suffix)
        record(self.base, self.src, graph, {})
        library = compiler(self.base, self.src, graph)
        self.assertEqual(library, self.base / 'ours')
        extra = library / 'Extra' / 'Stale.ir'
        extra.parent.mkdir()
        extra.write_text('stale')
        with self.assertRaisesRegex(ValueError, 'uncompared compiler IR'):
            compiler(self.base, self.src, graph)
        extra.unlink()
        (library / 'A.ir.sig').write_text('changed')
        with self.assertRaisesRegex(ValueError, 'changed'):
            compiler(self.base, self.src, graph)

    def test_toolchain(self):
        path = self.base / MANIFEST
        path.write_text(json.dumps(dict(json.loads(path.read_text()), toolchain='other')))
        with self.assertRaisesRegex(ValueError, 'toolchain'):
            self.reuse()


if __name__ == '__main__':
    unittest.main()
