"""Time the same checked interpolations across compilers and domain counts."""
from pathlib import Path
from statistics import median
from subprocess import check_output, run
import sys

from bench_compiled import sample


def workload():
    inputs, outputs = [], []
    for i in range(8192):
        text = f"{i:016x}"
        inputs.append(f'["Interpolate.repeated","{text}"]\n')
        outputs.append('"' + ":".join([text] * 8) + '"\n')
    return "".join(inputs).encode(), "".join(outputs).encode()


def measure(jobs, previous=None):
    if jobs < 2:
        raise SystemExit("choose at least two domains")
    directory = Path("_build/bench/interpolate")
    directory.mkdir(parents=True, exist_ok=True)
    seed = directory / "strings.ndjson"
    seed.write_bytes(check_output(["sh", "tools/prelude.sh", "instAppendString",
                                   "instToStringString", "instToStringBool", "Std.ToFormat.format",
                                   "Std.instToFormatString", "instToFormatOfToString"]))
    programs = []
    for name, compiler in [("current", "_build/default/bin/main.exe"), ("previous", previous)]:
        if not compiler:
            continue
        exe = directory / name
        run([compiler, "compile", "--native", "--prelude", seed, "-j", str(jobs), "-o", exe,
             "examples/Interpolate.lean", "Interpolate.repeated"], check=True)
        programs.append(exe)
    data = workload()
    runs = {(exe, j): [] for exe in programs for j in (1, jobs)}
    for i, j in enumerate([1, jobs, jobs, 1, 1, jobs, jobs, 1, 1, jobs]):
        for exe in programs[::1 if i % 2 == 0 else -1]:
            runs[exe, j].append(sample([exe, "--batch", "-j", str(j)], data))
    for exe in programs:
        a, b = [median(runs[exe, j]) for j in (1, jobs)]
        print(f"{exe.name} 1 domain {a:.5f}s, {jobs} domains {b:.5f}s, {a/b:.2f}x")


if __name__ == "__main__":
    measure(int(sys.argv[1]), *sys.argv[2:])
