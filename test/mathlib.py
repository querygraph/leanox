"""Compare a Mathlib source closure using its existing Lake dependency checkout."""
from argparse import ArgumentParser
import json
from pathlib import Path
from subprocess import check_output, run
import sys
from tempfile import TemporaryDirectory

from bootstrap_headers import compare_headers
from bootstrap_stage import SCANNER, import_graph
from frontend_oracle import DATA, HERE, TOOLCHAIN, source_path

INSTALLED = ('Init', 'Std', 'Lean', 'Lake')

# Lean options of the Mathlib and Batteries libraries (v4.36.0 and v4.37.0). Keep these
# scoped to each library, including when compiling a transitive dependency.
OPTIONS = {
    'Mathlib': [
        'pp.unicode.fun=true', 'autoImplicit=false', 'maxSynthPendingDepth=3',
        'weak.linter.unreachableTactic=false', 'weak.linter.unnecessarySeqFocus=false',
        'weak.linter.mathlibStandardSet=true', 'weak.linter.style.header=true',
        'weak.linter.checkInitImports=true', 'weak.linter.allScriptsDocumented=true',
        'weak.linter.style.longFile=1500',
    ],
    'Batteries': ['linter.missingDocs=true'],
}


def sources(tree, mathlib, packages):
    # The scanner and both compilers use module-relative paths. Never
    # expose the checkout's .lake/build or its precompiled dependencies.
    for name, directory in [('Mathlib', mathlib), ('Batteries', packages / 'batteries'),
                            ('ImportGraph', packages / 'importGraph'), ('Aesop', packages / 'aesop'),
                            ('Qq', packages / 'Qq'), ('ProofWidgets', packages / 'proofwidgets'),
                            ('LeanSearchClient', packages / 'LeanSearchClient'),
                            ('Plausible', packages / 'plausible')]:
        for path in (directory / name, directory / (name + '.lean')):
            (tree / path.name).symlink_to(path.resolve(strict=True))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('checkout', type=Path)
    parser.add_argument('runner', type=Path)
    parser.add_argument('comparator', type=Path)
    parser.add_argument('out', type=Path)
    parser.add_argument('roots', nargs='+')
    parser.add_argument('--jobs', type=int, default=8)
    parser.add_argument('--packages', type=Path)
    parser.add_argument('--extend', type=Path, help='reuse an explicitly selected comparison stage')
    parser.add_argument('--audit-partial', type=Path, metavar='CHECKER')
    parser.add_argument('--headers', action='store_true', help='compare source headers only')
    args = parser.parse_args()
    root = args.checkout.resolve()
    if (root / 'lean-toolchain').read_text().strip() != TOOLCHAIN.read_text().strip():
        parser.error('Mathlib and LeanOx must use the same Lean toolchain')
    manifest = json.loads((root / 'lake-manifest.json').read_text())
    packages = args.packages or root / manifest['packagesDir']
    with TemporaryDirectory() as temp:
        tree = Path(temp)
        sources(tree, root, packages)
        if args.headers:
            graph = import_graph(tree, args.roots, INSTALLED, jobs=args.jobs)
            if 'Mathlib' in args.roots:
                files = {str(path.relative_to(tree)) for path in (tree / 'Mathlib').rglob('*.lean')}
                missing = files.difference(map(source_path, graph))
                if missing:
                    parser.error(f'unreachable Mathlib sources: {sorted(missing)}')
            prefix = check_output(['lean', '--print-prefix'], cwd=HERE, text=True).strip()
            compare_headers(Path(prefix) / 'bin/lean', SCANNER, tree, graph)
            edges = sum(len(header.imports) for header in graph.values())
            print(f'{len(graph)} headers and {edges} ordered imports matched on 1 and 8 workers')
            return 0
        # Mathlib's own widget sources went into string literals in v4.37.0.
        widgets = {'src': root / 'widget/src', 'js': packages / 'proofwidgets/widget/js'}
        if not widgets['src'].exists():
            del widgets['src']
        for side in ('ours', 'theirs'):
            # Both libraries use include_str relative to the package root.
            widget = args.out / side / 'widget'
            widget.mkdir(parents=True, exist_ok=True)
            for name, path in widgets.items():
                target = path.resolve(strict=True)
                link = widget / name
                if link.resolve() != target:
                    link.symlink_to(target)
        cmd = [sys.executable, '-B', HERE / 'init_build.py', args.runner, args.out,
               str(args.jobs), *args.roots, '--sources', tree, '--compare', args.comparator]
        for path in widgets.values():
            cmd.extend(['--input-dir', path])
        if args.extend:
            cmd.extend(['--extend', args.extend])
        if args.audit_partial:
            cmd.extend(['--audit-partial', args.audit_partial])
        for lib in INSTALLED:
            cmd.extend(['--installed', lib])
        for lib, flags in OPTIONS.items():
            for flag in flags:
                cmd.extend(['--lean-option', lib, flag])
        # Importing runs persistent extension readers, which are outside
        # the declaration and IR comparisons.
        client = tree / 'CheckImports.lean'
        client.write_text(''.join(f'import {name}\n' for name in args.roots))
        cmd.extend(['--client', client])
        if 'Mathlib.Init' in args.roots:
            cmd.extend(['--client', DATA / 'MathlibInit.use.lean'])
        examples = {'Mathlib.Data.Int.Basic': 'MathlibInt.lean',
                    'Mathlib.Basic.Complex.Basic': 'MathlibComplex.lean'}
        for module, source in examples.items():
            if module in args.roots:
                cmd.extend(['--example', DATA / source])
        return run(cmd).returncode


if __name__ == '__main__':
    sys.exit(main())
