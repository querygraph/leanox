"""Probe unmodified slean fixtures. This measures source acceptance, not
agreement with slean's diagnostics, tactics, or executable output.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import subprocess
import sys


def probe(checker, root, path, timeout, oracle):
    # One domain per independent frontend process. The optional oracle
    # also invokes standard Lean on sources that elaborate natively.
    command = [checker, "native", "-j", "1", path]
    if oracle:
        command.insert(2, "--oracle")
    row = {"file": path.relative_to(root).as_posix()}
    try:
        run = subprocess.run(command, capture_output=True, text=True,
                             errors="replace", timeout=timeout)
    except subprocess.TimeoutExpired:
        return dict(row, status="timeout")
    log = (run.stderr + "\n" + run.stdout).strip()
    if run.returncode == 0 and (not oracle or "Lean default kernel accepts the solution" in log):
        status = "oracle_accepted" if oracle else "native_accepted"
    elif oracle and run.returncode == 2 and "leanox: standard Lean rejected " in log:
        status = "reference_rejected"
    elif run.returncode == 2 and log.startswith("leanox: " + str(path) + ":"):
        status = "diagnostic"
    elif run.returncode == 1 and "declarations," in log:
        status = "kernel_failure"
    else:
        status = "error"
    detail = log.replace(str(root) + "/", "").splitlines()
    first = detail[0] if detail else ""
    # The lexer reports the '#' token separately from the command name.
    # Record the source line's directive as a triage hint only.
    if status == "diagnostic" and 'near "#"' in first:
        location = re.search(r"\.lean:(\d+):\d+:", first)
        if location:
            lines = path.read_text(errors="replace").splitlines()
            index = int(location[1]) - 1
            if 0 <= index < len(lines):
                directive = re.search(r"#[a-zA-Z_]+", lines[index])
                if directive:
                    row["directive"] = directive[0]
    return dict(row, status=status, exit=run.returncode, first_line=first[:400])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("checker", type=Path)
    parser.add_argument("-j", type=int, default=4)
    parser.add_argument("--timeout", type=int, default=30)
    parser.add_argument("--oracle", action="store_true",
                        help="also run standard Lean on trusted fixture sources")
    args = parser.parse_args()
    if min(args.j, args.timeout) < 1:
        parser.error("jobs and timeout must be positive")
    root = (args.checkout / "tests/lean").resolve()
    paths = sorted(root.rglob("*.lean"))
    if not paths:
        parser.error(f"no Lean fixtures under {root}")
    checker = args.checker.resolve(strict=True)
    counts = Counter()
    with ThreadPoolExecutor(max_workers=args.j) as pool:
        for row in pool.map(lambda p: probe(checker, root, p, args.timeout, args.oracle), paths):
            counts[row["status"]] += 1
            print(json.dumps(row, ensure_ascii=False), flush=True)
    print(f"{len(paths)} fixtures, {dict(counts)}", file=sys.stderr)
    return int(bool(counts["timeout"] or counts["error"] or counts["kernel_failure"]))


if __name__ == "__main__":
    sys.exit(main())
