"""The IR evaluator agrees with standard Lean on a compiled module.

Lake builds test/data/ir/Probe.lean. Standard Lean evaluates each entry
point at several arguments. The evaluator then runs the same calls from
the IR companions of the probe and of the installed library, on one
domain and on several, and must print the same bytes."""
from difflib import unified_diff
from pathlib import Path
from struct import pack
from subprocess import PIPE, Popen, run
from select import select
import os
import shutil
import sys
from tempfile import TemporaryDirectory

runner = str(Path(sys.argv[1]).resolve())
root = Path(__file__).resolve().parent
pure = ('sumTo ranges digits arrays insertions repeatedAppend lists big strings textBuild chars words scramble mapBench hashing json '
        'options names structures thunks frameCalls benchClosure changingClosure primitiveCalls buildBytes integerObjects signedWords wordEdges crossWidths floats '
        'runtimeMisc identities expressions expressionEquality wideRoundTrip bvEvaluate '
        'printed metavariables assignmentKeys compilerFlags arithmetic437').split()
actions = ('refs files tasks heartbeats channels lockKinds processes timers timerQueue timerResume timerDrop '
           'sockets tcpCancel datagrams datagrams6 '
           'blockingQueries resourceQueries hardwareQueries titleQueries interfaceQueries windowsQueries initialized oleans '
           'imported droppedPromises cadical kernelQueries kernelChain kernelBinders kernelDeclarations '
           'kernelDiagnostics kernelInductives kernelInductiveErrors kernelCancellation '
           'kernelBudget kernelDepth kernelAnonymous inductiveAdds regionSave regionIdentity').split()
arguments = (0, 7, 64, 41, 168, 300)


def wide_structure():
    """Exercise Lean's 255 object slots followed by a raw machine word."""
    fields = ''.join(f'  x{i} : Nat\n' for i in range(255))
    values = ', '.join(f'n + {i}' for i in range(255))
    return f"""module
public section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
structure Wide where
{fields}  word : UInt64

@[noinline] def mkWide (n : Nat) : Wide := ⟨{values}, n.toUInt64⟩
def wideRoundTrip (n : Nat) : Nat :=
  let w := mkWide n
  w.x254 + w.x1 + w.word.toNat
"""


with TemporaryDirectory() as tmp:
    package = Path(tmp) / 'package'
    package.mkdir()
    (package / 'lean-toolchain').write_text((root.parent / 'lean-toolchain').read_text())
    (package / 'lakefile.toml').write_text('name = "probe"\n[[lean_lib]]\nname = "Probe"\n')
    shutil.copytree(root / 'data/ir', package, dirs_exist_ok=True)
    (package / 'Probe/Wide.lean').write_text(wide_structure())
    run(['lake', 'build', 'Probe', 'Probe.Wide'], cwd=package, capture_output=True, check=True)
    built = package / '.lake/build/lib/lean'
    installed = run(['lean', '--print-libdir'], cwd=package, text=True, capture_output=True,
                    check=True).stdout.strip()

    calls = [(f, n) for f in pure + actions for n in arguments]
    calls.append(('repeatedAppend', 8192))
    calls.append(('cadicalCancel', 14))
    calls.append(('cadicalStop', 14))
    calls.append(('contended', 8))
    script = Path(tmp) / 'Run.lean'
    listing = Path(tmp) / 'calls.txt'

    def stock(env=os.environ):
        return run(['lean', script], text=True, capture_output=True, check=True, timeout=120,
                   cwd=package, env={**env, 'LEAN_PATH': str(built)}).stdout

    def compare_calls(batch, env, *, owned=False):
        script.write_text('import Probe\nimport Probe.Wide\n' + ''.join(
            f'#eval IO.println ({f} {n})\n' if f in pure else f'#eval do IO.println (← {f} {n})\n'
            for f, n in batch))
        expected = stock(env)
        assert expected.count('\n') >= len(batch), expected
        listing.write_text(''.join(f'{f} {n}\n' for f, n in batch))
        for jobs in ('1', '8'):
            result = run([runner, '-j', jobs, '-I', built, '-I', installed, '--calls', listing],
                         text=True, capture_output=True, timeout=600, env=env)
            assert result.returncode == 0, result.stdout + result.stderr
            if owned:
                assert 'collections: 0 minor, 0 full' in result.stderr, result.stderr
            if result.stdout != expected:
                raise AssertionError(''.join(unified_diff(
                    expected.splitlines(keepends=True), result.stdout.splitlines(keepends=True),
                    fromfile='Lean', tofile=f'LeanOx (-j {jobs})')))

    # In a fresh runner every outstanding promise here has a native
    # owner. Idle workers alone must not cause drop detection to run.
    compare_calls([(op, n) for op in ('sockets', 'timerOwned', 'blockingQueries') for n in arguments],
                  dict(os.environ, LEANOX_GC_TRACE='1'), owned=True)
    compare_calls(calls, os.environ)
    compare_calls([('environmentChanges', n) for n in arguments], os.environ)
    # Each runner needs an otherwise idle loop for this process-wide query.
    compare_calls([("loopActivity", 1024)], os.environ)
    # A signal reaches the whole process, so concurrent signal probes
    # would resolve each other's promises: one call per runner.
    for n in (0, 7):
        compare_calls([('signals', n)], os.environ)
    # Configuration persists on the event domain. Keep other probes at defaults.
    compare_calls([('configureLoop', n) for n in range(1, 7)], os.environ)
    library = Path(tmp) / 'libLeanOx Test.so'
    run(['cc', '-shared', '-fPIC', '-x', 'c', '-', '-o', library], check=True,
        text=True, input='int leanox_present(void) { return 42; }\n')
    compare_calls([('libraryQueries', n) for n in arguments],
                  dict(os.environ, LEANOX_TEST_LIBRARY=str(library)))
    system = [('systemQueries', n) for n in arguments]
    env = dict(os.environ, LEANOX_TEST_VALUE='a=b=c')
    env.pop('LEANOX_MISSING_VALUE', None)
    for path in ('', tmp + '///'):
        compare_calls(system, dict(env, TMPDIR=path))
    env.pop('TMPDIR', None)
    compare_calls(system, dict(env, TMP=tmp, TEMP='/'))

    # Replacing the runner during a long build must not break IO.appPath.
    probe = Path(tmp) / 'runner'
    shutil.copy(runner, probe)
    original = str(probe.resolve())
    with Popen([probe, '-I', built, '-I', installed, 'afterReplacement', '0'],
               text=True, stdin=PIPE, stdout=PIPE) as process:
        try:
            assert select([process.stdout], [], [], 60)[0], 'runner did not start'
            assert process.stdout.readline() == 'ready\n'
            probe.rename(probe.with_suffix('.old'))
            output, _ = process.communicate('continue\n', timeout=60)
            assert process.returncode == 0 and output.strip() == original, output
        finally:
            if process.poll() is None:
                process.kill()

    # A wide frontier of suspended parents exercises fiber resumption
    # across collections. Each root spawns 9,840 descendants.
    script.write_text('import Probe\n#eval IO.println (nestedSum 8)\n')
    roots = 21
    listing.write_text('nestedSum 8\n' * roots)
    result = run([runner, '-j', '8', '-I', built, '-I', installed, '--calls', listing],
                 text=True, capture_output=True, check=True, timeout=120)
    assert result.stdout == stock() * roots, result.stdout

    # A symmetric bug can survive a round trip on one implementation.
    # Exchange compacted signed integers in both directions.
    def exchange(fn, path):
        script.write_text(f'import Probe.Region\n#eval do IO.println (← {fn} "{path}")\n')
        return stock()

    values = exchange('writeInts', 'lean.region')
    listing.write_text("readInts 'lean.region\nwriteInts 'ox.region\n")
    result = run([runner, '-I', built, '-I', installed, '--calls', listing], cwd=package,
                 text=True, capture_output=True, check=True, timeout=60)
    assert result.stdout == values * 2, result.stdout
    assert exchange('readInts', 'ox.region') == values

    # Increase both GMP counts by whole 64 KiB pages. The short size
    # still agrees, but the claimed limbs extend beyond the region.
    data = (package / 'ox.region').read_bytes()
    counts = pack('<ii', 8189, 8189)
    assert data.count(counts) == 1
    too_many = 8189 + 8 * 8192
    (package / 'invalid.region').write_bytes(data.replace(counts, pack('<ii', too_many, too_many)))
    result = run([runner, '-I', built, '-I', installed, 'readInts', "'invalid.region"],
                 cwd=package, text=True, capture_output=True, timeout=60)
    assert result.returncode == 1 and 'invalid GMP bignum' in result.stdout, result.stdout

    # A step budget bounds each call, and a failure names the call's problem.
    result = run([runner, '-I', built, '-I', installed, '--fuel', '50', 'hashing', '64'],
                 text=True, capture_output=True, timeout=600)
    assert result.returncode == 1 and 'IR step budget exhausted' in result.stdout, result.stdout
    result = run([runner, '-I', built, '-I', installed, 'missing', '1'],
                 text=True, capture_output=True, timeout=600)
    assert result.returncode == 1 and 'unknown function missing' in result.stdout, result.stdout

    # The native library aborts on a contract violation. Exercise the
    # guards only on the LeanOx side, including an unfinished clause.
    listing.write_text(''.join(f'cadicalInvalid {n}\n' for n in range(5)))
    result = run([runner, '-I', built, '-I', installed, '--calls', listing],
                 text=True, capture_output=True, timeout=60)
    assert result.returncode == 1 and result.stdout.count('CaDiCaL') == 5, result

    # A host exception can strand the caller on a different promise.
    # Later calls on the same domain and concurrent calls must survive.
    listing.write_text('sumTo 7\ntaskGuard 0\nsumTo 8\n')
    for jobs in ('1', '8'):
        result = run([runner, '-j', jobs, '-I', built, '-I', installed, '--calls', listing],
                     text=True, capture_output=True, timeout=60)
        assert result.returncode == 1, result
        assert result.stdout.splitlines() == ['21', 'error: invalid CaDiCaL literal 0', '28'], result
