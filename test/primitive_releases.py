"""Each release's own Init is accepted; one with any definition changed is not.

The change keeps the declaration well typed: a binary operation on Nat
gets the body of another. The kernel computes these natively, so only
the comparison with the pinned definitions can refuse it."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

OPERATIONS = ("Nat.add", "Nat.mul", "Nat.gcd")


def check(leanox, path):
    r = subprocess.run([leanox, "check", "-j", "2", path], capture_output=True, text=True)
    return r.returncode, r.stderr


def names(records):
    out = {0: ""}
    for r in records:
        if "str" in r and "in" in r:
            out[r["in"]] = (out[r["str"]["pre"]] + "." + r["str"]["str"]).lstrip(".")
        elif "num" in r and "in" in r:
            out[r["in"]] = f"{out[r['num']['pre']]}.{r['num']['i']}"
    return out


leanox, *releases = sys.argv[1:]
assert releases, "name the exports to test"
with tempfile.TemporaryDirectory() as tmp:
    changed = Path(tmp) / "changed.ndjson"
    for release in releases:
        code, err = check(leanox, release)
        assert code == 0 and " 0 errors" in err, (release, err)
        lines = Path(release).read_text().splitlines()
        records = [json.loads(line) for line in lines]
        name = names(records)
        at = {name[r["def"]["name"]]: i for i, r in enumerate(records) if "def" in r}
        for op in OPERATIONS:
            i = at[op]
            nat = next(r["ie"] for r in records if "const" in r and name[r["const"]["name"]] == "Nat")
            top = max(r["ie"] for r in records if "ie" in r)
            body = [{"ie": top + 1, "bvar": 1},
                    {"ie": top + 2, "lam": {"name": 0, "type": nat, "body": top + 1, "binderInfo": "default"}},
                    {"ie": top + 3, "lam": {"name": 0, "type": nat, "body": top + 2, "binderInfo": "default"}}]
            record = json.loads(lines[i])
            record["def"]["value"] = top + 3
            # The new terms take numbers after all the others, so the
            # changed definition and what follows it move to the end.
            terms = [line for line, r in zip(lines[i:], records[i:]) if "ie" in r or "in" in r or "il" in r]
            rest = [line for line, r in zip(lines[i + 1:], records[i + 1:])
                    if not ("ie" in r or "in" in r or "il" in r)]
            changed.write_text("\n".join(lines[:i] + terms + [json.dumps(b) for b in body]
                                         + [json.dumps(record)] + rest) + "\n")
            code, err = check(leanox, changed)
            assert code == 1 and f"primitive dependency {op} differs" in err, (release, op, code, err[-600:])
    print(f"{len(releases)} releases accepted; {len(OPERATIONS)} changed operations of each refused")
