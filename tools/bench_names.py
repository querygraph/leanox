"""Time repeated batches of calls checked against standard Lean."""
import json
from pathlib import Path
from statistics import median
from subprocess import run
import sys
from time import perf_counter

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "test"))
from names import reference_cases


def measure(jobs, previous=None):
    if jobs < 2:
        raise SystemExit("choose at least two domains")
    example = Path("examples/Names.lean")
    work = Path("_build/bench")
    work.mkdir(parents=True, exist_ok=True)
    cases = reference_cases(example, work / "CompareNames.lean")
    executable = work / "names"
    run(["_build/default/bin/main.exe", "compile", "--native", "--no-axioms", "-j", str(jobs),
         "-o", executable, example, *sorted({req[0] for req, _ in cases})], check=True)
    calls = cases * 24
    data = "".join(json.dumps(req, ensure_ascii=False) + "\n" for req, _ in calls).encode()
    expected = [result for _, result in calls]
    programs = [executable] + ([Path(previous)] if previous else [])
    times = {(exe, j): [] for exe in programs for j in (1, jobs)}
    reference = None
    for i, j in enumerate([1, jobs, jobs, 1, 1, jobs, jobs, 1, 1, jobs]):
        for exe in (programs if i % 2 == 0 else reversed(programs)):
            start = perf_counter()
            p = run([exe, "--batch", "-j", str(j)], input=data, capture_output=True, check=True)
            times[exe, j].append(perf_counter() - start)
            if reference is None:
                if list(map(json.loads, p.stdout.splitlines())) != expected:
                    raise SystemExit("result differs from Lean")
                reference = p.stdout
            if p.stderr or p.stdout != reference:
                raise SystemExit(f"output mismatch for {exe} at -j {j}")
    print(f"{len(calls)} calls match Lean")
    for exe in programs:
        a, b = (median(times[exe, j]) for j in (1, jobs))
        print(f"{exe} median wall time, 1 domain {a:.4f}s, {jobs} domains {b:.4f}s, {a/b:.2f}x")


if __name__ == "__main__":
    measure(int(sys.argv[1]), *sys.argv[2:])
