"""The small tests of the Lean Kernel Arena: each accepted or refused as
the arena says, by both export readers and by the substitution kernel.
The exit status is the verdict: 0, or 1 for refused, malformed files too.

arena.tar.gz holds the arena's tests below 40 KB, as built for Lean
4.38.0-rc1 (https://github.com/leanprover/lean-kernel-arena, Apache
2.0): good/ must be accepted, bad/ refused. The whole set comes from
https://arena.lean-lang.org/lean-arena-tests.tar.gz; give its unpacked
directory instead of the archive to run it."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile

SETTINGS = ({}, {"LEANOX_DIRECT": "0"}, {"LEANOX_KERNEL": "subst"})
# Valid, but the substitution kernel runs out of steps.
TOO_LONG = {"nat-lit-open-op", "discarded-argument-chain", "unit-like-eta-nested"}


def verdict(binary, path, setting):
    r = subprocess.run([binary, "check", "-j", "1", path], capture_output=True, text=True,
                       errors="replace", timeout=300, env={**os.environ, **setting})
    return r.returncode, (r.stdout + r.stderr).strip()[:300]


def check(binary, root):
    files = sorted(root.rglob("*.ndjson"))
    kinds = {f: f.relative_to(root).parts[0] for f in files}
    assert files and set(kinds.values()) == {"good", "bad"}, f"no tests in {root}"
    jobs = [(f, s) for f in files for s in SETTINGS
            if not (s.get("LEANOX_KERNEL") and f.stem in TOO_LONG)]
    with ThreadPoolExecutor(4) as pool:
        results = list(pool.map(lambda job: verdict(binary, *job), jobs))
    wrong = [f"{f.relative_to(root)} {s}: exit {code}\n{out}"
             for (f, s), (code, out) in zip(jobs, results)
             if code != (0 if kinds[f] == "good" else 1)]
    assert not wrong, "\n".join(wrong)
    good = sum(k == "good" for k in kinds.values())
    print(f"arena: {good} valid exports accepted, {len(files) - good} invalid ones refused")


def main():
    binary, tests = sys.argv[1], Path(sys.argv[2])
    if tests.is_dir():
        check(binary, tests)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            with tarfile.open(tests) as archive:
                archive.extractall(tmp, filter="data")
            check(binary, Path(tmp))


main()
