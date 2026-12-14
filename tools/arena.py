"""Check pinned Lean Kernel Arena suites and standalone exports."""
import argparse
import time
from collections import Counter
from pathlib import Path
import re
import subprocess
import sys


def small_fixtures(root):
    built = root / "_build" / "tests"
    for group in ("bugs", "corner-cases", "other"):
        specs = sorted((root / "tests" / group).glob("*.yaml"))
        if not specs:
            sys.exit(f"missing Arena tests in {root}/tests/{group}")
        for spec in specs:
            # These suites declare the expected outcome as a plain YAML scalar.
            outcome = re.search(r"^outcome: (accept|reject|either)\s*$",
                                spec.read_text(), re.MULTILINE)
            if not outcome:
                sys.exit(f"unknown outcome in {spec}")
            yield built / group / (spec.stem + ".ndjson"), outcome.group(1)
    for folder, expected, size in [("good", "accept", 94), ("bad", "reject", 47)]:
        paths = sorted((built / "tutorial" / folder).glob("*.ndjson"))
        if len(paths) != size:
            sys.exit(f"expected {size} tutorial/{folder} exports, found {len(paths)}")
        for path in paths:
            yield path, expected


def verdict(result):
    log = result.stderr
    if any(marker in log for marker in ("exhausted", "exceeds numeral budget",
                                        "Fatal error", "unsupported format")):
        return "error"
    if result.returncode == 0:
        return "accept"
    if result.returncode == 1 and re.search(r"\d+ declarations, [1-9]\d* errors,", log):
        return "reject"
    # Exit 2 also covers invocation and I/O errors. Only these specific
    # validation errors are verdicts for the malformed Arena exports.
    if result.returncode == 2 and re.match(
        r"leanox: (?:line [0-9]+: )?(wrong recursor set|inconsistent mutual group|"
        r"duplicate universe parameter|invalid recursor arity|duplicate declaration|"
        r"unsupported definition safety)", log
    ):
        return "reject"
    return "error"


CORE = ("init-prelude", "init", "std")


def fixtures(root, selected):
    tests = root / "tests"
    built = root / "_build" / "tests"
    if "small" in selected:
        for path, outcome in small_fixtures(root):
            yield path, outcome, 30
    specs = []
    if "perf" in selected:
        specs = sorted((tests / "perf").glob("*.yaml"))
        if not specs:
            sys.exit(f"missing performance tests in {tests}")
    for name in selected:
        if name not in ("small", "perf"):
            specs.extend(tests / (item + ".yaml") for item in (CORE if name == "core" else [name]))
    for spec in dict.fromkeys(specs):
        text = spec.read_text()
        outcome = re.search(r"^outcome: (accept|reject|either)$", text, re.MULTILINE)
        timeout = re.search(r"^timeout: ([0-9]+)$", text, re.MULTILINE)
        if not outcome or not timeout:
            sys.exit(f"unknown outcome or timeout in {spec}")
        yield built / spec.relative_to(tests).with_suffix(".ndjson"), outcome.group(1), int(timeout.group(1))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("checker", type=Path)
    parser.add_argument("-j", "--jobs", type=int, default=4)
    parser.add_argument("--fuel", type=int, help="override kernel steps per declaration")
    parser.add_argument("--suite", action="append", choices=[
        "small", "core", "perf", *CORE, "mathlib", "cedar", "con-leche",
        "cslib", "navier-stokes-euler", "reachability"])
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("jobs must be positive")
    root, checker = args.root, args.checker
    command = [checker, "check", "-j", str(args.jobs)]
    if args.fuel is not None:
        if args.fuel < 1:
            parser.error("fuel must be positive")
        command.extend(["--fuel", str(args.fuel)])
        print(f"Kernel budget per declaration = {args.fuel} steps", flush=True)
    counts = Counter()
    failed = 0
    for path, expected, timeout in fixtures(root, args.suite or ["small"]):
        name = path.relative_to(root / "_build" / "tests")
        if not path.is_file():
            print(f"MISSING {name}")
            failed += 1
            continue
        start = time.monotonic()
        try:
            result = subprocess.run([*command, path],
                                    capture_output=True, text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            print(f"TIMEOUT {name}")
            failed += 1
            continue
        actual = verdict(result)
        if args.suite:
            print(f"{name}: {actual} in {time.monotonic() - start:.2f}s", flush=True)
        counts[expected, actual] += 1
        if actual == "error" or expected not in ("either", actual):
            print(f"FAIL {name} expected {expected}, got {actual}\n{result.stderr[:480]}")
            failed += 1
    for (expected, actual), count in sorted(counts.items()):
        print(f"{expected:>6} -> {actual:>6}  {count}")
    print(f"{sum(counts.values())} exports, {failed} failures")
    return int(failed > 0)


if __name__ == "__main__":
    sys.exit(main())
