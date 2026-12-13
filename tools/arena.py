"""Check the four small correctness suites at the pinned Lean Kernel Arena revision."""
from collections import Counter
from pathlib import Path
import re
import subprocess
import sys


def fixtures(root):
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


def main():
    root, checker = map(Path, sys.argv[1:])
    counts = Counter()
    failed = 0
    for path, expected in fixtures(root):
        name = path.relative_to(root / "_build" / "tests")
        if not path.is_file():
            print(f"MISSING {name}")
            failed += 1
            continue
        try:
            result = subprocess.run([checker, "check", "-j", "4", path],
                                    capture_output=True, text=True, timeout=30)
        except subprocess.TimeoutExpired:
            print(f"TIMEOUT {name}")
            failed += 1
            continue
        actual = verdict(result)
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
