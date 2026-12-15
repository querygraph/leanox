"""Build Lean modules with Lean's front end on LeanOx, in parallel.

    python3 test/init_build.py RUNNER OUT JOBS MODULE...

Compiles each MODULE and everything it imports, from the pinned
toolchain's sources, in dependency order on JOBS processes, as Lake runs
one `lean` per module. Each module imports what LeanOx wrote for its
imports. Lean compiles the same modules the same way in OUT/theirs, and
each module's messages must be Lean's. Prints one line per module with
both times."""
from concurrent.futures import ThreadPoolExecutor, FIRST_COMPLETED, wait
from pathlib import Path
from subprocess import run
import os
import re
import shutil
import sys
import time

runner, out, jobs = str(Path(sys.argv[1]).resolve()), Path(sys.argv[2]).resolve(), int(sys.argv[3])
roots = sys.argv[4:]
here = Path(__file__).resolve().parent
toolchain = here.parent / 'lean-toolchain'

out.mkdir(parents=True, exist_ok=True)
shutil.copy(toolchain, out / 'lean-toolchain')
pinned = lambda *args: run(['lean', *args], cwd=out, text=True, capture_output=True,
                           check=True).stdout.strip()
sources = Path(pinned('--print-prefix')) / 'src/lean'
installed = pinned('--print-libdir')

# Front.compile, built once (see test/front_end.py).
package = out / 'front'
package.mkdir(exist_ok=True)
shutil.copy(toolchain, package / 'lean-toolchain')
(package / 'lakefile.toml').write_text('name = "front"\n[[lean_lib]]\nname = "Front"\n')
shutil.copy(here / 'data/front/Front.lean', package / 'Front.lean')
run(['lake', 'build', 'Front'], cwd=package, capture_output=True, check=True)
built = package / '.lake/build/lib/lean'

def path(module): return module.replace('.', '/')

def imports(module):
    header = []
    for line in (sources / (path(module) + '.lean')).read_text().splitlines():
        m = re.match(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)', line)
        if m: header.append(m.group(1))
        elif line.strip() and not re.match(r'^(module|prelude|--|/-|\s)', line) and header: break
    return header

graph = {}
def visit(module):
    if module not in graph:
        graph[module] = imports(module)
        for m in graph[module]: visit(m)
for r in roots: visit(r)

def compile(module):
    stem = path(module)
    times = {}
    for side in ('theirs', 'ours'):
        d = out / side
        (d / stem).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(sources / (stem + '.lean'), d / (stem + '.lean'))
        shutil.copy(toolchain, d / 'lean-toolchain')
        env = {**os.environ, 'LEAN_PATH': str(d)}
        start = time.time()
        if side == 'theirs':
            r = run(['lean', '-o', stem + '.olean', stem + '.lean'], cwd=d, text=True,
                    capture_output=True, env=env)
            messages = r.stdout
        else:
            # A module is a whole program run, not a probe: no step budget.
            r = run([runner, '--fuel', str(2**62 - 1), '-I', str(built), '-I', installed,
                     '--init', 'Lean', 'Front.compile', '0'],
                    cwd=d, text=True, capture_output=True,
                    env={**env, 'LEANOX_FILE': stem + '.lean', 'LEANOX_OLEAN': stem + '.olean',
                         'LEANOX_MODULE': module})
            messages = r.stdout[:-1] if r.returncode == 0 else r.stdout + r.stderr
        times[side] = (time.time() - start, messages, r.returncode)
    same = times['ours'][1] == times['theirs'][1] and (out / 'ours' / (stem + '.olean')).exists()
    return module, times['theirs'][0], times['ours'][0], same, times['ours'][1]

done, failed, running = set(), [], {}
start = time.time()
with ThreadPoolExecutor(jobs) as pool:
    while len(done) + len(failed) < len(graph):
        for m, deps in graph.items():
            if m not in done and m not in running and m not in failed \
                    and all(d in done for d in deps) and len(running) < jobs:
                running[m] = pool.submit(compile, m)
        if not running:
            break  # what remains imports a failed module
        finished, _ = wait(running.values(), return_when=FIRST_COMPLETED)
        for f in finished:
            module, lean_s, ox_s, same, messages = f.result()
            del running[module]
            (done.add if same else failed.append)(module)
            print(f'{module} lean {lean_s:.1f}s leanox {ox_s:.1f}s {"same" if same else "DIFFERENT"}',
                  flush=True)
            if not same: print(messages[:2000], flush=True)
print(f'{len(done)} of {len(graph)} modules equal to Lean, {len(failed)} different, '
      f'{time.time() - start:.0f}s on {jobs} processes', flush=True)
sys.exit(1 if failed or len(done) < len(graph) else 0)
