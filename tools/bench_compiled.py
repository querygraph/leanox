"""Check each result and compare compiled runtime with kernel reduction."""

from pathlib import Path
from statistics import median
import subprocess
import sys
from time import perf_counter


def data(count, start):
    inputs = "".join(f'["sumDown",{start+i},{i}]\n' for i in range(count))
    outputs = "".join(f"{(start+i)*(start+i+1)//2+i}\n" for i in range(count))
    return inputs.encode(), outputs.encode()


def sample(command, workload, kernel=False):
    inputs, expected = workload
    start = perf_counter()
    result = subprocess.run(command, input=inputs, capture_output=True)
    elapsed = perf_counter() - start
    if result.returncode or result.stdout != expected:
        raise RuntimeError(f"{command} failed or returned incorrect output {result.stderr[:250]}")
    return float(result.stderr) if kernel else elapsed


def main():
    parallel = int(sys.argv[1])
    if parallel < 2:
        sys.exit("set JOBS to at least two")
    target = Path("_build/bench/sumdown")
    target.parent.mkdir(parents=True, exist_ok=True)
    start = perf_counter()
    subprocess.run(["_build/default/bin/main.exe", "compile", "--native",
                    "--no-axioms", "-j", str(parallel), "-o", target,
                    "examples/Equations.lean", "sumDown"], check=True)
    print(f"Build and check {perf_counter()-start:.4f} s")
    small = data(128, 600)
    large = data(512, 150000)
    times = {1: [], parallel: []}
    for jobs in [1, parallel, parallel, 1, 1, parallel]:
        binary = [target, "--batch", "-j", str(jobs)]
        kernel = ["_build/default/tools/bench_reduce.exe", str(jobs)]
        times[jobs].append((sample(kernel, small, True), sample(binary, small),
                            sample(binary, large)))
    labels = ["Kernel 128", "Compiled 128", "Compiled 512 large"]
    for i, label in enumerate(labels):
        one, many = (median(t[i] for t in samples) for samples in times.values())
        print(f"{label}   {one:.6f} s at 1, {many:.6f} s at {parallel}, {one/many:.2f}x")


if __name__ == "__main__":
    main()
