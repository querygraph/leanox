"""Compare LakeMain on LeanOx with stock Lake in a local multi-package build."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import json
import os
import shutil
import sys

from frontend_oracle import TOOLCHAIN, compare


def workspace(root):
    shutil.copy(TOOLCHAIN, root)
    config = 'name = "test"\n[[lean_lib]]\nname = "Test"\n'
    sources = {
        'Same': 'def same := 0\n',
        'Similar': 'module\npublic def similar : String := "{dep}"\n',
        'Diff': 'def different := "{dep}"\n',
    }
    for dep in ['depA', 'depB']:
        config += f'[[require]]\nname = "{dep}"\npath = "{dep}"\n'
        package = root / dep
        package.mkdir()
        libs = ''.join(f'[[lean_lib]]\nname = "{name}"\n' for name in sources)
        (package / 'lakefile.toml').write_text('name = "dep"\n' + libs)
        for name, source in sources.items():
            (package / f'{name}.lean').write_text(source.format(dep=dep))
    (root / 'lakefile.toml').write_text(config)
    # A quoted dot belongs to the directory name, not the module path.
    numeric = root / 'Test' / '12.34'
    numeric.mkdir(parents=True)
    (numeric / '5.lean').write_text('def numeric := 42\n')
    for name in sources:
        header = 'module\n' if name == 'Similar' else ''
        (root / 'Test' / f'Import{name}.lean').write_text(header + f'import {name}\n')

    # Importing only Similar's public interface works. Asking for its
    # implementation distinguishes the two definitions.
    (root / 'Test/ImportAll.lean').write_text('module\nimport all Similar\n')


def exercise(root, command, env):
    root.mkdir()
    workspace(root)
    results = {}
    ambiguous = 'could not disambiguate'
    for error, args in [
        (None, ['--version']),
        (None, ['resolve-deps']),
        (None, ['-q', 'build', 'Test.ImportSame']),
        (None, ['-q', 'build', 'Test.ImportSimilar']),
        (ambiguous, ['-q', 'build', 'Test.ImportAll']),
        (ambiguous, ['-q', 'build', 'Test.ImportDiff']),
        (None, ['setup-file', 'Test/ImportSimilar.lean']),
        (ambiguous, ['setup-file', 'Test/ImportDiff.lean']),
        (None, ['-q', 'build', '+Test.ImportSimilar:ltar']),
        (None, ['-q', 'build', 'Test.«12.34».«5»']),
        (None, ['-q', 'build', '+Test.«12.34».«5»:ltar']),
        ('unknown module facet', ['-q', 'build', '+Test.«12.34».«5»:unknown']),
    ]:
        p = run([*command, *args], cwd=root, text=True, capture_output=True,
                timeout=120, env=env)
        assert p.returncode == (1 if error else 0), p
        if error:
            assert error in p.stdout + p.stderr, p
        results[' '.join(args)] = p.stdout, p.stderr
    for dep in ['depA', 'depB']:
        for name in ['Same', 'Similar', 'Diff']:
            assert (root / dep / '.lake/build/lib/lean' / f'{name}.olean').is_file()
    artifacts = {p.relative_to(root): p.read_bytes() for p in root.rglob('*')
                 if p.suffix in ('.olean', '.server', '.private', '.ir', '.sig', '.ltar')
                 or p.name == 'lake-manifest.json'}
    assert Path('.lake/build/lib/lean/Test/12.34/5.olean') in artifacts
    assert any(p.suffix == '.ltar' for p in artifacts), artifacts.keys()
    return results, artifacts


def configure(root, package):
    (root / 'lakefile.lean').write_text(
        f'import Lake\nopen Lake DSL\npackage {package}\nlean_lib Demo\n')


def demo(root):
    root.mkdir()
    shutil.copy(TOOLCHAIN, root)
    (root / 'Demo.lean').write_text('def two := 2\n')
    configure(root, 'demo')
    return root / '.lake/config/0/lakefile.olean'


def configuration(root, writer, reader, env):
    """Make each implementation consume the other's compiled lakefile."""
    cache = demo(root)

    def setup(command, package):
        p = run([*command, 'setup-file', 'Demo.lean'], cwd=root, text=True,
                capture_output=True, timeout=120, check=True, env=env)
        assert json.loads(p.stdout)['package'] == package, p
        return p.stdout, p.stderr

    def stamp():
        st = cache.stat()
        return st.st_ino, st.st_mtime_ns

    cold = setup(writer, 'demo')
    before = stamp()
    warm = setup(reader, 'demo')
    assert stamp() == before, 'recompiled an unchanged lakefile'
    configure(root, 'changed')
    changed = setup(reader, 'changed')
    assert stamp() != before, 'retained stale lakefile'
    return cold, warm, changed


def toolchain():
    prefix = Path(run(['lean', '--print-prefix'], text=True, capture_output=True,
                      check=True).stdout.strip())
    env = dict(os.environ, LEAN_SYSROOT=str(prefix), LAKE_HOME=str(prefix), LEAN_PATH='')
    return prefix, env


def executable(runner, lib, module, *options):
    return [Path(runner).resolve(), *options, '-I', lib.resolve(), '--root', module,
            '--fuel', str(2**62 - 1), '--entry', 'main']


def lake_main(runner, lib, *options):
    return executable(runner, lib, 'LakeMain', *options)


def check(runner, lib=None):
    prefix, env = toolchain()
    command = lake_main(runner, lib or prefix / 'lib/lean')
    with TemporaryDirectory() as tmp:
        # setup-file reports absolute paths. Reuse the location with no build state.
        root = Path(tmp) / 'project'
        native = [prefix / 'bin/lake']
        expected, stock = exercise(root, native, env)
        shutil.rmtree(root)
        actual, built = exercise(root, command, env)
        for args in expected:
            for a, b in zip(expected[args], actual[args]):
                compare(a, b)
        assert stock.keys() == built.keys(), stock.keys() ^ built.keys()
        for path in stock:
            assert stock[path] == built[path], path
        config = Path(tmp) / 'config'
        first = configuration(config, native, command, env)
        shutil.rmtree(config)
        second = configuration(config, command, native, env)
        assert first == second, (first, second)
        print('Lean and LeanOx reused and invalidated each other’s compiled lakefile')
        print(f'LakeMain matched stock Lake on {len(actual)} commands and {len(built)} artifacts')


if __name__ == '__main__':
    check(sys.argv[1], Path(sys.argv[2]) if len(sys.argv) > 2 else None)
