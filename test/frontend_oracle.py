"""Run Lean and the LeanOx IR frontend on isolated copies of a module."""
from dataclasses import dataclass
from difflib import unified_diff
from pathlib import Path
from subprocess import PIPE, run
import json
import os
import shutil
import signal
import time

HERE = Path(__file__).resolve().parent
DATA = HERE / 'data/front'
TOOLCHAIN = HERE.parent / 'lean-toolchain'
LIBRARY_OUTPUTS = ('.olean', '.olean.server', '.olean.private', '.ir.sig', '.ir')


@dataclass(frozen=True)
class Header:
    imports: tuple[str, ...] = ()
    is_module: bool = True


def check_inventory(library, graph):
    installed = {'.'.join(p.relative_to(library).with_suffix('').parts)
                 for p in library.rglob('*.olean')}
    if installed != graph.keys():
        raise ValueError(f'missing sources: {sorted(installed - graph.keys())}, '
                         f'uninstalled sources: {sorted(graph.keys() - installed)}')


class CompileFailure(RuntimeError):
    """A compiler failed to run to completion or to write its output."""


def stem(module):
    return module.replace('.', '/')


def source_path(module):
    """Lake has its own source root but shares the installed module layout."""
    root = 'lake/' if module.partition('.')[0] in ('Lake', 'LakeMain') else ''
    return root + stem(module) + '.lean'


def compare(expected, actual):
    if expected != actual:
        raise AssertionError(''.join(unified_diff(
            expected.splitlines(keepends=True), actual.splitlines(keepends=True),
            fromfile='Lean', tofile='LeanOx')))


def compile_command(runner, compiler, source, output):
    return [runner, '--fuel', str(2**62 - 1), '-I', compiler, '--compile', source, output]


def build_shell(runner, compiler, directory):
    shutil.copy(HERE.parent / 'tools/Run.lean', directory)
    # The linked compiler provides both executable IR and source imports.
    # A stock compiler on PATH must not participate in this step.
    cmd = compile_command(runner, compiler, 'Run.lean', 'Run.olean')
    run(cmd, cwd=directory, env=dict(os.environ, LEAN_PATH=str(compiler), PATH=os.devnull),
        timeout=300, check=True)


class Frontend:
    """Invoke each compiler in its own process with an explicit import path."""

    def __init__(self, runner, *, installed_imports=True):
        self.runner = Path(runner).resolve()

        def pinned(arg):
            return Path(run(['lean', arg], cwd=HERE.parent, capture_output=True,
                            text=True, check=True).stdout.strip())

        self.installed = pinned('--print-libdir')
        self.installed_imports = installed_imports
        prefix = pinned('--print-prefix')
        self.sources = prefix / 'src/lean'
        # bv_decide locates its LRAT solver next to lean, or on PATH.
        self.path = os.pathsep.join((str(prefix / 'bin'), os.environ['PATH']))

    def import_graph(self, roots, installed=()):
        """Use Lake's header parser on one frontier at a time, including meta imports."""
        graph = {}
        pending = set(roots)
        while pending:
            modules = sorted(pending)
            pending.clear()
            paths = ''.join(source_path(m) + '\n' for m in modules)
            result = run(['lean', '--deps-json', '--stdin'], cwd=self.sources, text=True,
                         env=dict(os.environ, PATH=self.path, LEAN_PATH=str(self.installed)),
                         input=paths, stdout=PIPE, check=True)
            # Lean returns an entry for every path, even on a header error.
            rows = json.loads(result.stdout)['imports']
            if len(rows) != len(modules):
                raise ValueError(f'got {len(rows)} headers for {len(modules)} modules')
            for module, row in zip(modules, rows):
                if row['errors']:
                    raise ValueError(module + ': ' + '\n'.join(row['errors']))
                # Keep external edges for the comparison with the .olean header.
                header = row['result']
                deps = tuple(dep['module'] for dep in header['imports'])
                graph[module] = Header(deps, header['isModule'])
                pending.update(m for m in deps if m.partition('.')[0] not in installed)
            pending.difference_update(graph)
        return graph

    def compile(self, directory, module, *, leanox, source=None, timeout=None, expect_error=None,
                extra_env=None, compiler_ir=None):
        prefix = stem(module)
        src, obj = prefix + '.lean', prefix + '.olean'
        (directory / src).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(source or self.sources / source_path(module), directory / src)
        env = dict(os.environ, LEAN_PATH=str(directory), PATH=self.path)
        if extra_env:
            env.update(extra_env)
        if leanox:
            if self.installed_imports:
                env['LEAN_PATH'] += os.pathsep + str(self.installed)
            cmd = compile_command(self.runner, compiler_ir or self.installed, src, obj)
        else:
            cmd = ['lean', '-o', obj, src]
        # A previous attempt in the same tree must not count as success.
        for suffix in LIBRARY_OUTPUTS:
            (directory / (prefix + suffix)).unlink(missing_ok=True)
        start = time.monotonic()
        result = run(cmd, cwd=directory, env=env, text=True, capture_output=True, timeout=timeout)
        elapsed = time.monotonic() - start
        stdout = result.stdout
        reject = expect_error is not None
        code = 1 if reject else 0
        status = result.returncode
        if status != code:
            reason = (f'signal {-status} ({signal.strsignal(-status)})' if status < 0
                      else f'exit {status}, expected {code}')
            raise CompileFailure(f'{module} ({cmd[0]}) {reason}\n{stdout}{result.stderr}')
        if not reject and not (directory / obj).is_file():
            raise CompileFailure(f'{module} ({cmd[0]}) missing {obj}\n{stdout}{result.stderr}')
        if leanox and result.stderr:
            raise AssertionError(result.stderr)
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

    def compare_modules(self, comparator, jobs, names, *, headers=None):
        """Check public and full declarations, including proof terms."""
        command = [comparator, str(jobs), self.theirs, self.ours]
        if headers is not None:
            command.append('--imports')
        lines = (m if headers is None else '\t'.join([m, *headers[m].imports]) for m in sorted(names))
        run(command, input=''.join(line + '\n' for line in lines), text=True, check=True)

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
