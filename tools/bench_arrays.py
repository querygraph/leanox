"""Time a single parallel traversal and independently check its checksum."""
from pathlib import Path
from statistics import median
import subprocess
import sys
from time import perf_counter

name = "ParallelArrays.checksum"


def checksum(count, rounds):
    # Compute the composed affine function once. The Lean input applies
    # each step separately to each element, then sums the results.
    scale, offset, modulus = 1, 0, 2147483647
    for _ in range(rounds):
        scale = (48271 * scale) % modulus
        offset = (48271 * offset + 1) % modulus
    return sum((scale * i + offset) % modulus for i in range(count))


def main(jobs, baseline=None):
    if jobs < 2:
        sys.exit("choose at least two domains")
    root = Path("_build/bench/Arrays")
    root.mkdir(exist_ok=True, parents=True)
    exe = root / "run"
    src = Path("examples/ParallelArrays.lean")
    checker = Path("_build/default/bin/main.exe")
    prelude = Path("_build/arrays.ndjson")
    subprocess.run([checker, "compile", "--native", "--prelude", prelude, "-j", str(jobs),
                    "-o", exe, src, name], check=True)
    # A single request divides its map among workers. The final fold is sequential.
    count, rounds = 65536, 256
    expected = str(checksum(count, rounds))
    print(f"{count} elements, {rounds} steps, checksum {expected}")
    versions = [exe] if baseline is None else [exe, Path(baseline)]
    times = {(cmd, j): [] for cmd in versions for j in (1, jobs)}
    for i, j in enumerate([1, jobs, jobs, 1, 1, jobs]):
        for cmd in versions[::1 if i % 2 == 0 else -1]:
            line = f'["{name}",{count},{rounds}]\n'
            start = perf_counter()
            out = subprocess.check_output([cmd, "--batch", "-j", str(j)], input=line, text=True)
            times[cmd, j].append(perf_counter()-start)
            if out.strip() != expected:
                raise AssertionError((cmd, j, out, expected))
    for cmd in versions:
        one, many = (median(times[cmd, j]) for j in (1, jobs))
        print(f"{cmd} {one:.4f} s on 1, {many:.4f} s on {jobs} domains, {one/many:.2f}x")


if __name__ == "__main__":
    main(int(sys.argv[1]), *sys.argv[2:])
