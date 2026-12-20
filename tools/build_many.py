#!/usr/bin/env python3
"""Build Lean modules with a few long-lived LeanOx runners.

Usage: build_many.py [--fresh | --stock | --recycle N] RUNNER LIBDIR ROOT OUT WORKERS DOMAINS SOURCE...

Each worker is one `RUNNER --compile-many -` process, linked and
initialized once (start-up is about half of a small module's compile).
A module is sent to an idle worker when its imports among SOURCES are
built. Sources are paths under ROOT; outputs go to OUT in module layout,
which precedes LIBDIR on LEAN_PATH so later modules import them.
--fresh starts a new runner for every module instead, for comparison.
--stock runs RUNNER as stock `lean -j DOMAINS -o OUT SRC` per module,
for the same comparison against Lean over the same DAG.
--recycle N (default 32) replaces a runner after N modules. A runner
frees each module's environment, but its heap stays fragmented and its
lazily initialized program state grows to a bound; on Std a runner
restarted every 32 modules ran about 4% faster than one never restarted.
Prints per-module status and the wall time; exits nonzero on a failure.
"""
import os, re, subprocess, sys, threading, time, queue

args = sys.argv[1:]
stock = args[:1] == ["--stock"]
fresh = stock or args[:1] == ["--fresh"]
if fresh:
    args = args[1:]
recycle = 32
if args[:1] == ["--recycle"]:
    recycle, args = int(args[1]), args[2:]
runner, libdir, root, out, workers, domains = args[:6]
workers, domains = int(workers), int(domains)
sources = args[6:]

def module(src):
    return src[:-len(".lean")].replace("/", ".")

header = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)")
mods = {module(s): s for s in sources}

def imports(path):
    with open(path) as f:
        text = f.read()
    # The header: module, prelude and imports, after comments (nesting /- -/).
    i, depth = 0, 0
    clean = []
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1; i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1; i += 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            i = text.find("\n", i) if text.find("\n", i) >= 0 else len(text)
        else:
            clean.append(text[i]); i += 1
    found = []
    for line in "".join(clean).splitlines():
        line = line.strip()
        if line in ("module", "prelude") or not line:
            continue
        hit = header.match(line)
        if not hit:
            break
        found.append(hit.group(1))
    return found

# A module waits for the modules of SOURCES it imports, directly or
# through modules outside SOURCES (whose sources under ROOT are read
# when present: a prebuilt module there still imports rebuilt ones).
outside = {}
def through(name):
    if name not in outside:
        outside[name] = set()
        path = os.path.join(root, name.replace(".", "/") + ".lean")
        if os.path.exists(path):
            for i in imports(path):
                outside[name] |= {i} if i in mods else through(i)
    return outside[name]

deps = {}
for m, s in mods.items():
    deps[m] = set()
    for i in imports(os.path.join(root, s)):
        deps[m] |= {i} if i in mods else through(i)

env = dict(os.environ, LEAN_PATH=out + ":" + libdir, LEANOX_MAX_DOMAINS=str(domains))
done, failed, sent = set(), [], set()
events = queue.Queue()

def start():
    p = subprocess.Popen([runner, "-j", str(domains), "-I", libdir, "--fuel",
                          "4611686018427387903", "--compile-many", "-"],
                         cwd=root, env=env, stdin=subprocess.PIPE,
                         stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
    def watch():
        for line in p.stderr:
            if line.startswith("leanox-done "):
                _, status, src = line.rstrip("\n").split(" ", 2)
                events.put((p, module(src), int(status)))
            else:
                sys.stderr.write(line)
        events.put((p, None, None))
    threading.Thread(target=watch, daemon=True).start()
    return p

def lean(m, o):
    p = subprocess.Popen([runner, "-j", str(domains), "-o", o, mods[m]], cwd=root, env=env,
                         stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL)
    def wait():
        events.put((p, m, p.wait()))
        events.put((p, None, None))
    threading.Thread(target=wait, daemon=True).start()
    return p

def send(p, m):
    o = os.path.join(out, mods[m][:-len(".lean")] + ".olean")
    os.makedirs(os.path.dirname(o), exist_ok=True)
    sent.add(m)
    if stock:
        lean(m, o)
        return
    if fresh:
        p = start()
    p.stdin.write(f"{mods[m]} {o}\n")
    p.stdin.flush()
    if fresh:
        p.stdin.close()

t0 = time.time()
uses = {}
idle = [None if fresh else start() for _ in range(workers)]
busy = 0
while len(done) + len(failed) < len(mods):
    ready = [m for m in mods if m not in sent and deps[m] <= done]
    while idle and ready:
        send(idle.pop(), ready.pop(0))
        busy += 1
    if busy == 0:
        failed += [m for m in mods if m not in sent]  # blocked by a failure
        break
    p, m, status = events.get()
    if m is None:
        if stock or p.stdin.closed:
            continue  # a fresh runner ends after its one module
        sys.exit("a runner exited unexpectedly")
    busy -= 1
    (done.add(m) if status == 0 else failed.append(m))
    print(f"{'ok' if status == 0 else 'FAILED'} {m} {time.time() - t0:.2f}s", flush=True)
    if not fresh:
        uses[p] = uses.get(p, 0) + 1
        if uses[p] >= recycle:
            p.stdin.close()  # it exits after its last module; a new one replaces it
            p = start()
    idle.append(None if fresh else p)
for p in idle:
    if p is not None:
        p.stdin.close()
        p.wait()
print(f"{len(done)} built, {len(failed)} failed, {time.time() - t0:.2f}s wall")
sys.exit(1 if failed else 0)
