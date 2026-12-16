"""Exercise the source planner in isolation and against the pinned inventory."""
import json
import os
from pathlib import Path
from subprocess import check_output
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

from bootstrap_stage import import_graph
from frontend_oracle import Header, check_inventory, source_path


def scan(command, sources, paths):
    data = ''.join(path + '\n' for path in paths)
    return json.loads(check_output([*command, '--deps-json'],
                                   cwd=sources, text=True, input=data))['imports']


def isolated(root, scanner):
    (root / 'lake/Lake').mkdir(parents=True)
    (root / 'lake/Lake/Demo.lean').write_text('prelude\n')
    (root / 'Foo.lean').write_text(
        'module\nprelude\n/- /- nested -/ -/ import Lake.Demo\n/-! end -/\nimport Ignored')
    (root / 'Root.lean').write_text(
        'module\nprelude\npublic import «Foo»\nmeta import Foo\nimport all Foo\nimport Ext.A')
    (root / 'Bad.lean').write_text('module\nimport 1')
    graph = import_graph(root, ['Root'], ['Ext'], jobs=8, scanner=scanner)
    assert graph == {'Root': Header(('Foo', 'Foo', 'Foo', 'Ext.A')),
                     'Foo': Header(('Lake.Demo',)), 'Lake.Demo': Header((), False)}
    rows = scan([scanner, '8'], root, ['Root.lean', 'Bad.lean', 'Missing.lean', 'Root.lean'])
    assert rows[0] == rows[-1] and not rows[0]['errors']
    assert all(row['errors'] for row in rows[1:3])
    for name in ('Bad', 'Missing'):
        try:
            import_graph(root, [name], jobs=1, scanner=scanner)
        except ValueError as error:
            assert name in str(error)
        else:
            raise AssertionError(f'accepted {name}')


def inventory(scanner):
    prefix = Path(check_output(['lean', '--print-prefix'], text=True).strip())
    sources = prefix / 'src/lean'
    roots = ['Lean', 'Lake.All', 'LakeMain', 'LeanChecker', 'LeanExport', 'LeanIR', 'Leanc']
    graph = import_graph(sources, roots, jobs=8, scanner=scanner)
    check_inventory(prefix / 'lib/lean', graph)
    compare_headers(prefix / 'bin/lean', scanner, sources, graph)


def compare_headers(lean, scanner, sources, graph):
    paths = sorted(map(source_path, graph))
    expected = scan([lean, '--stdin'], sources, paths)
    for jobs in ('1', '8'):
        rows = scan([scanner, jobs], sources, paths)
        assert len(rows) == len(expected) == len(paths)
        for path, ours, stock in zip(paths, rows, expected):
            assert ours == stock, (path, ours, stock)


if __name__ == '__main__':
    scanner = Path(sys.argv[1]).resolve()
    with TemporaryDirectory() as directory, patch.dict(os.environ, PATH=os.devnull):
        isolated(Path(directory), scanner)
    if '--oracle' in sys.argv:
        inventory(scanner)
