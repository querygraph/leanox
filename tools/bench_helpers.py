"""Benchmark captured naturals in checked local recursive functions."""
from pathlib import Path
from statistics import median
from subprocess import run
import sys

from bench_compiled import sample


def workloads():
    inputs, outputs = [], []
    for i in range(512):
        n, step, seed = 65536 + i, 17 + i, 3 * i
        inputs.append(f'["LocalRec.repeatAdd",{step},{n},{seed}]\n')
        outputs.append(f"{step*n+seed}\n")
    yield "addition", ("".join(inputs).encode(), "".join(outputs).encode())

    # Sum k*m^k for k in [0,n) in increasing order. The Lean program
    # evaluates the same polynomial in descending order by Horner's rule.
    inputs, outputs = [], []
    m, modulus, power, total = 48271, 2147483647, 1, 0
    for k in range(32768 + 512):
        if k >= 32768:
            seed = 3 * k
            inputs.append(f'["Helpers.rolling",{m},{modulus},{k},{seed}]\n')
            outputs.append(f"{(total + seed * power) % modulus}\n")
        total = (total + k * power) % modulus
        power = (power * m) % modulus
    yield "polynomial", ("".join(inputs).encode(), "".join(outputs).encode())


def measure(jobs, previous=None):
    if jobs < 2:
        raise SystemExit("choose at least two domains")
    directory = Path("_build/bench/helpers")
    directory.mkdir(parents=True, exist_ok=True)
    source = directory / "Benchmark.lean"
    source.write_text(Path("proofs/LocalRec.lean").read_text() + "\n" +
                      Path("examples/Helpers.lean").read_text())
    programs = []
    for name, checker in [("current", "_build/default/bin/main.exe"), ("previous", previous)]:
        if not checker:
            continue
        program = directory / name
        run([checker, "compile", "--native", "--no-axioms", "-j", str(jobs), "-o", program,
             source, "LocalRec.repeatAdd", "Helpers.rolling"], check=True)
        programs.append(program)
    for label, data in workloads():
        times = {(exe, j): [] for exe in programs for j in (1, jobs)}
        for i, j in enumerate([1, jobs, jobs, 1, 1, jobs, jobs, 1, 1, jobs]):
            for exe in programs[::1 if i % 2 == 0 else -1]:
                times[exe, j].append(sample([exe, "--batch", "-j", str(j)], data))
        for exe in programs:
            a, b = (median(times[exe, j]) for j in (1, jobs))
            print(f"{label} {exe.name}  1 domain {a:.5f}s  {jobs} domains {b:.5f}s  {a/b:.2f}x")


if __name__ == "__main__":
    measure(int(sys.argv[1]), *sys.argv[2:])
