"""Run Lean and the LeanOx IR frontend on isolated copies of a module."""
from difflib import unified_diff
from pathlib import Path
from subprocess import run
import os
import shutil
import time

HERE = Path(__file__).resolve().parent
DATA = HERE / 'data/front'
TOOLCHAIN = HERE.parent / 'lean-toolchain'


def stem(module):
    return module.replace('.', '/')


def compare(expected, actual):
    if expected != actual:
        raise AssertionError(''.join(unified_diff(
            expected.splitlines(keepends=True), actual.splitlines(keepends=True),
            fromfile='Lean', tofile='LeanOx')))


class Frontend:
    """Build Front.compile once. Each module runs in its own process."""

    def __init__(self, runner, package):
        self.runner = Path(runner).resolve()
        package.mkdir(parents=True, exist_ok=True)
        shutil.copy(TOOLCHAIN, package / 'lean-toolchain')
        (package / 'lakefile.toml').write_text('name = "front"\n[[lean_lib]]\nname = "Front"\n')
        shutil.copy(DATA / 'Front.lean', package / 'Front.lean')
        run(['lake', 'build', 'Front'], cwd=package, capture_output=True, check=True)
        self.built = package / '.lake/build/lib/lean'

        def pinned(arg):
            return Path(run(['lean', arg], cwd=package, capture_output=True,
                            text=True, check=True).stdout.strip())

        self.installed = pinned('--print-libdir')
        prefix = pinned('--print-prefix')
        self.sources = prefix / 'src/lean'
        # bv_decide locates its LRAT solver next to lean, or on PATH.
        self.path = os.pathsep.join((str(prefix / 'bin'), os.environ['PATH']))

    def imports(self, module):
        # Use Lean's header parser, including implicit and meta imports.
        source = self.sources / (stem(module) + '.lean')
        deps = run(['lean', '--deps', source], cwd=self.sources, text=True,
                   env=dict(os.environ, PATH=self.path, LEAN_PATH=str(self.installed)),
                   capture_output=True, check=True)
        for obj in deps.stdout.splitlines():
            path = Path(obj).relative_to(self.installed)
            yield '.'.join(path.with_suffix('').parts)

    def compile(self, directory, module, *, leanox, source=None, timeout=None, expect_error=None,
                extra_env=None):
        src, obj = stem(module) + '.lean', stem(module) + '.olean'
        (directory / src).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(source or self.sources / src, directory / src)
        env = dict(os.environ, LEAN_PATH=str(directory), PATH=self.path)
        if extra_env:
            env.update(extra_env)
        if leanox:
            cmd = [self.runner, '--fuel', str(2**62 - 1), '-I', self.built,
                   '-I', self.installed, '--init', 'Lean', 'Front.compile', '0']
            env.update(LEANOX_FILE=src, LEANOX_OLEAN=obj, LEANOX_MODULE=module)
        else:
            cmd = ['lean', '-o', obj, src]
        start = time.monotonic()
        result = run(cmd, cwd=directory, env=env, text=True, capture_output=True, timeout=timeout)
        elapsed = time.monotonic() - start
        # Lean reports a rejected file with status 1. Front.compile
        # reports it in the final result line of a successful IR call.
        stdout = result.stdout
        reject = expect_error is not None
        code = 1 if reject and not leanox else 0
        if result.returncode != code or (not reject and not (directory / obj).is_file()):
            raise AssertionError(f'{module} ({cmd[0]})\n{stdout}{result.stderr}')
        if leanox:
            marker = 'failed\n' if reject else '\n'
            if stdout != marker and not stdout.endswith('\n' + marker):
                raise AssertionError(stdout + result.stderr)
            if not all(s.startswith('link ') for s in result.stderr.splitlines()):
                raise AssertionError(result.stderr)
            stdout = stdout[:-len(marker)]
        if reject and expect_error not in stdout:
            raise AssertionError(f'{module} missing {expect_error!r}\n{stdout}{result.stderr}')
        return elapsed, stdout


class Outputs:
    """Each side reads its own dependencies. Stock Lean tests both products."""

    def __init__(self, root):
        self.ours, self.theirs = root / 'ours', root / 'theirs'
        for d in (self.ours, self.theirs):
            d.mkdir(parents=True, exist_ok=True)
            shutil.copy(TOOLCHAIN, d / 'lean-toolchain')

    def check(self, frontend, module, **kwargs):
        lean_s, expected = frontend.compile(self.theirs, module, leanox=False, **kwargs)
        ox_s, actual = frontend.compile(self.ours, module, leanox=True, **kwargs)
        compare(expected, actual)
        return lean_s, ox_s

    def compare_modules(self, comparator, jobs, names):
        """Check public and full declarations, including proof terms."""
        run([comparator, str(jobs), self.theirs, self.ours],
            input=''.join(m + '\n' for m in sorted(names)), text=True, check=True)

    def client(self, source):
        def use(directory):
            shutil.copy(source, directory / 'Use.lean')
            result = run(['lean', 'Use.lean'], cwd=directory, text=True, capture_output=True,
                         env=dict(os.environ, LEAN_PATH=str(directory)))
            if result.returncode:
                raise AssertionError(f'{directory}\n{result.stdout}{result.stderr}')
            return result.stdout
        expected = use(self.theirs)
        compare(expected, use(self.ours))
        return expected
