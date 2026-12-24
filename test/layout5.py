"""Lean 4.38's file layout, by data/Layout5.olean (made by Layout5.lean).

The module checks, also from its cache, and its export has the flags
and the big numeral that Lean's own exporter writes."""
import json
import os
import subprocess
import sys
import tempfile

FLAGS = ("isImpredicative", "isK", "hasProjections", "hasEta", "hasLargeElim")
EXPECTED = {
    "Nat": (False, False, False, False, True),
    "Eq": (False, True, False, False, True),
    "Pair": (False, False, True, True, True),
    "Plain": (False, False, True, False, True),
    "Tree": (False, False, False, False, True),
}


def run(cache, *args):
    r = subprocess.run(args, capture_output=True, text=True, env={**os.environ, "LEANOX_CACHE": cache})
    assert r.returncode == 0, r.stdout + r.stderr
    return r.stdout, r.stderr


def main():
    binary, module = sys.argv[1:]
    with tempfile.TemporaryDirectory() as cache:
        for setting in (cache, cache, "off"):
            assert "20 declarations, 0 errors, 0 axioms" in run(setting, binary, "check", module)[1]
    names, flags, numerals = {0: ""}, {}, []
    for line in run("off", binary, "export", module)[0].splitlines():
        record = json.loads(line)
        if "in" in record:
            names[record["in"]] = record["str"]["str"] if "str" in record else ""
        numerals += [int(record["natVal"])] if "natVal" in record else []
        for t in record.get("inductive", {}).get("types", []):
            flags[names[t["name"]]] = tuple(t[f] for f in FLAGS)
    assert flags == EXPECTED, flags
    assert numerals == [2**70 + 3], numerals
    print("Lean 4.38's file layout: checked and exported")


main()
