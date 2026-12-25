"""Two equal terms that differ only at the leaves of a deep nest.

An attempt at comparing arguments has a limited number of steps. Here it
runs out of them many levels above the bottom; were every level to try
again with as few, the whole would take their product. The shape is that
of the Lean Kernel Arena's perf/unit-like-eta-fail."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

DEPTH = 40000


def export(out):
    names, exprs = {"": 0}, [0]

    def put(record):
        out.write(json.dumps(record) + "\n")

    def name(s):
        if s not in names:
            names[s] = len(names)
            put({"in": names[s], "str": {"pre": 0, "str": s}})
        return names[s]

    def expr(record):
        exprs[0] += 1
        put({"ie": exprs[0] - 1, **record})
        return exprs[0] - 1

    def const(s):
        return expr({"const": {"name": name(s), "us": []}})

    def app(f, *args):
        for a in args:
            f = expr({"app": {"fn": f, "arg": a}})
        return f

    def binder(kind, ty, body):
        return expr({kind: {"name": 0, "type": ty, "body": body, "binderInfo": "default"}})

    def axiom(s, ty):
        put({"axiom": {"name": name(s), "levelParams": [], "type": ty, "isUnsafe": False}})

    def define(s, ty, value, height):
        n = name(s)
        put({"def": {"name": n, "all": [n], "levelParams": [], "type": ty, "value": value,
                     "hints": {"regular": height}, "safety": "safe"}})

    put({"meta": {"format": {"version": "3.1.0"}}})
    put({"il": 1, "succ": 0})
    prop, type_ = expr({"sort": 0}), expr({"sort": 1})
    var = [expr({"bvar": i}) for i in range(2)]
    axiom("T", type_)
    t = const("T")
    unary = binder("forallE", t, t)
    binary = binder("forallE", t, unary)
    axiom("base", t)
    axiom("node", binary)
    axiom("leaf", unary)
    axiom("P", binder("forallE", t, prop))
    # def forget (x : T) : T := base        def join (a b : T) : T := node a b
    define("forget", unary, binder("lam", t, const("base")), 1)
    define("join", binary, binder("lam", t, binder("lam", t, app(const("node"), var[1], var[0]))), 1)
    left = right = const("base")
    join, forget, leaf = const("join"), const("forget"), const("leaf")
    a, b = const("base"), app(leaf, const("base"))
    for _ in range(DEPTH):
        a, b = app(leaf, a), app(leaf, b)
        left, right = app(join, left, app(forget, a)), app(join, right, app(forget, b))
    axiom("holds", app(const("P"), left))
    define("same", app(const("P"), right), const("holds"), 1)


with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp) / "deep.ndjson"
    with path.open("w") as f:
        export(f)
    r = subprocess.run([sys.argv[1], "check", "-j", "1", path], capture_output=True, text=True,
                       env={**os.environ, "LEANOX_CACHE": "off"})
    assert r.returncode == 0 and " 0 errors" in r.stderr, r.stdout + r.stderr
    print(f"a nest of {DEPTH} arguments compares equal")
