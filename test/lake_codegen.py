"""Exercise Lake's postponed code generation with both executable roots."""
from pathlib import Path
from shlex import join, quote
from subprocess import run
from tempfile import TemporaryDirectory
import shutil
import sys

from lake_cli import TOOLCHAIN, executable, toolchain


def project(root):
    shutil.copy(TOOLCHAIN, root)
    (root / 'lakefile.toml').write_text('''name = "pc"
[leanOptions]
experimental.module = true
compiler.postponeCompile = true
[[lean_lib]]
name = "Pc"
''')
    (root / 'Pc').mkdir()
    (root / 'Pc/A.lean').write_text('module\npublic def twice (n : Nat) := n + n\n')
    (root / 'Pc/B.lean').write_text(
        'module\npublic import Pc.A\npublic def four (n : Nat) := twice (twice n)\n')
    (root / 'Client.lean').write_text('import Pc.B\n#eval four 21\n')


def check(runner, comparator, lib=None):
    prefix, env = toolchain()
    # A bootstrap may use the compiled frontend. Its checked selection
    # includes Lean functions outside LeanIR's own import closure.
    extra = ('--root', 'Lean') if lib else ()
    lib = (lib or prefix / 'lib/lean').resolve()

    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        project(root)
        build = root / '.lake/build'
        stock = root / 'reference'
        log = root / 'invocations'
        sysroot = root / 'sysroot'
        (sysroot / 'bin').mkdir(parents=True)
        (sysroot / 'lib').symlink_to(prefix / 'lib')
        env.update(LEAN_SYSROOT=str(sysroot))
        leanir = sysroot / 'bin/leanir'
        lean = sysroot / 'bin/lean'

        def lake(cmd, *args, success=True):
            p = run([*cmd, '-q', *args], cwd=root, env=env, text=True,
                    capture_output=True, timeout=120)
            assert (p.returncode == 0) == success, p
            return p.returncode, p.stdout, p.stderr

        def calls():
            # Each Lake process may query the compiler identity.
            return [Path(s).name for s in log.read_text().splitlines() if s != '--githash']

        def exercise(cmd, *, track=False):
            cold = lake(cmd, 'build', 'Pc.B:c')
            if track:
                initial = calls()
                # B elaboration and A code generation can run concurrently.
                assert sorted(initial) == ['A.irsetup.json', 'A.lean', 'B.irsetup.json', 'B.lean'], initial
            replay = lake(cmd, '--no-build', 'build', 'Pc.B:c')
            (build / 'lib/lean/Pc/B.ir').unlink()
            stale = lake(cmd, '--no-build', 'build', 'Pc.B:c', success=False)
            if track:
                assert calls() == initial, calls()
            rebuilt = lake(cmd, 'build', 'Pc.B:c')
            if track:
                assert calls() == [*initial, 'B.irsetup.json'], calls()
            return cold, replay, stale, rebuilt

        # Reuse the same absolute paths for both implementations.
        lean.symlink_to(prefix / 'bin/lean')
        leanir.symlink_to(prefix / 'bin/leanir')
        expected = exercise([prefix / 'bin/lake'])
        build.rename(stock)
        # Seed the shell once. Both package elaboration and postponed
        # code generation then run under LeanOx, in separate processes.
        shell = root / 'shell'
        shell.mkdir()
        shutil.copy(TOOLCHAIN.parent / 'tools/Run.lean', shell)
        run([prefix / 'bin/lean', '-o', 'Run.olean', 'Run.lean'], cwd=shell, check=True)

        def install(path, command):
            path.unlink()
            path.write_text(
                '#!/bin/sh\n'
                f'echo "$1" >> {quote(str(log))}\n'
                f'export LEAN_PATH="$LEAN_PATH":{quote(str(lib))}\n'
                f'exec {join(map(str, command))} "$@"\n')
            path.chmod(0o755)

        install(lean, [runner, '-j', '8', '-I', shell, '-I', lib, '--root', 'Run',
                       '--init', 'Lean', '--fuel', str(2**62-1), '--entry', 'LeanOx.shell'])
        install(leanir, executable(runner, lib, 'LeanIR', '-j', '8', *extra))
        command = executable(runner, lib, 'LakeMain', '-j', '8')
        actual = exercise(command, track=True)
        assert actual == expected, (actual, expected)

        for name in ['A', 'B']:
            for ext in ['c', 'irsetup.json']:
                path = Path(f'ir/Pc/{name}.{ext}')
                assert (stock / path).read_bytes() == (build / path).read_bytes(), path
        artifacts = build / 'lib/lean'
        for flags in ([], ['--ir']):
            run([comparator, '8', stock / 'lib/lean', artifacts, *flags], check=True,
                text=True, input='Pc.A\nPc.B\n')
        client = run([prefix / 'bin/lean', 'Client.lean'], cwd=root, check=True,
                     capture_output=True, text=True, env=dict(env, LEAN_PATH=str(artifacts)))
        assert client.stdout.strip() == '84', client
        print('LakeMain and LeanIR generated matching C and rebuilt only the missing IR')


if __name__ == '__main__':
    check(*(Path(arg).resolve() for arg in sys.argv[1:]))
