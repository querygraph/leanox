"""Cross-read Lake artifact caches and compare package URL map handling."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import shutil
import sys

from lake_cli import lake_main, toolchain


def build_versions(base, writer, reader, env):
    dep, root, cache = (base / name for name in ('dep', 'root', 'cache'))
    dep.mkdir()
    root.mkdir()
    (dep / 'lakefile.toml').write_text(
        'name = "dep"\nenableArtifactCache = true\n[[lean_lib]]\nname = "Dep"\n')
    (root / 'lakefile.toml').write_text(
        'name = "root"\nenableArtifactCache = false\n'
        '[[require]]\nname = "dep"\npath = "../dep"\n[[lean_lib]]\nname = "R"\n')
    mappings = cache / 'outputs/dep'
    env = dict(env, LAKE_CACHE_DIR=str(cache))
    for step, version in enumerate([1, 2, 1]):
        (dep / 'Dep.lean').write_text(f'def d := {version}\n')
        (root / 'R.lean').write_text(f'import Dep\nexample : d = {version} := rfl\n')
        restore = step == 2
        if restore:
            shutil.rmtree(dep / '.lake/build')
        command = reader if restore else writer
        p = run([*command, 'build', 'R'], cwd=root, env=env, text=True,
                capture_output=True, timeout=120)
        assert p.returncode == 0 and 'Built R ' in p.stdout, p
        assert ('Built Dep ' in p.stdout) == (not restore), p
        assert len(list(mappings.glob('*.json'))) == min(2, step + 1), p
        assert not (cache / 'outputs/root').exists()
        snapshot = {f.relative_to(cache): f.read_bytes() for f in cache.rglob('*') if f.is_file()}
        assert any(f.suffix == '.olean' for f in snapshot), snapshot.keys()
        if restore:
            assert snapshot == previous, 'restoring a version changed the cache'
        else:
            previous = snapshot
    return snapshot


def url_maps(root, native, runner, env):
    for value, status in [
        ('{"b.c":"one","a":"two","«a»":"three"}', 0),
        ('{"a.«b.c»":"é"}', 0),
        ('{"a":1}', 1),
        ('{"a":"x",}', 1),
    ]:
        def invoke(command):
            p = run([*command, 'env', 'printenv', 'LAKE_PKG_URL_MAP'], cwd=root,
                    env=dict(env, LAKE_PKG_URL_MAP=value), text=True,
                    capture_output=True, timeout=120)
            assert p.returncode == status, p
            assert (p.stdout if status == 0 else p.stderr), p
            return p.stdout, p.stderr
        expected, actual = invoke(native), invoke(runner)
        assert expected == actual, (value, expected, actual)


def check(runner, library=None):
    prefix, env = toolchain()
    native = [prefix / 'bin/lake']
    command = lake_main(runner, library or prefix / 'lib/lean')
    with TemporaryDirectory() as tmp:
        base = Path(tmp)
        env.pop('LAKE_PKG_URL_MAP', None)
        env.pop('LAKE_ARTIFACT_CACHE', None)
        url_maps(base, native, command, dict(env, LAKE_CACHE_DIR=str(base / 'url-cache')))
        expected = build_versions(base, native, command, env)
        for name in ('dep', 'root', 'cache'):
            shutil.rmtree(base / name)
        actual = build_versions(base, command, native, env)
        assert expected == actual, 'different cache mappings or artifacts'
        print(f'Lake restored both caches and matched {len(actual)} files and four URL maps')


if __name__ == '__main__':
    check(sys.argv[1], Path(sys.argv[2]) if len(sys.argv) > 2 else None)
