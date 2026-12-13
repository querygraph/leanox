"""Compare the same higher-order loop with and without an inline request."""
from pathlib import Path
from statistics import median
import subprocess
import sys

from bench_compiled import sample

source = """def twice (f : Nat → Nat) (x : Nat) := f (f x)

def accumulate (n acc : Nat) : Nat :=
  match n with
  | 0 => acc
  | k + 1 => accumulate k (twice (fun x => x + k) acc)

theorem result : accumulate 10 12 = 102 := rfl
"""


def main(jobs):
    if jobs < 2:
        sys.exit("choose at least two domains for comparison")
    output = Path("_build/bench/inlining")
    output.mkdir(parents=True, exist_ok=True)
    checker = "_build/default/bin/main.exe"
    versions = ["ordinary", "inline"]
    serial_export = None
    for name, attr in zip(versions, ["", "@[inline] "]):
        src = output / (name.capitalize() + ".lean")
        src.write_text(attr + source, encoding="utf-8")
        export = subprocess.check_output([checker, "export", "--no-axioms", "-j",
                                          str(1 if not attr else jobs), src])
        if serial_export is not None and serial_export != export:
            sys.exit("a compiler hint changed the kernel declarations")
        serial_export = export
        subprocess.run([checker, "compile", "--native", "-j", str(jobs), "--no-axioms",
                        "-o", output / name, src, "accumulate"], check=True)

    rows = [(100000 + i, 3 * i) for i in range(256)]
    inputs = "".join(f'["accumulate",{n},{a}]\n' for n, a in rows)
    expected = "".join(f"{n*(n-1)+a}\n" for n, a in rows)
    workload = inputs.encode(), expected.encode()
    times = {(name, j): [] for name in versions for j in (1, jobs)}
    for i, j in enumerate([1, jobs, jobs, 1, 1, jobs]):
        for name in versions[::1 if i % 2 == 0 else -1]:
            t = sample([output / name, "--batch", "-j", str(j)], workload)
            times[name, j].append(t)
    for name in versions:
        a, b = (median(times[name, j]) for j in (1, jobs))
        print(f"{name}: {a:.4f} s on 1, {b:.4f} s on {jobs} domains, {a/b:.2f}x")


if __name__ == "__main__":
    main(int(sys.argv[1]))
