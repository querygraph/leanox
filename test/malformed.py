"""Exports that are not Lean's: every reader and both kernels refuse them.

The cases follow the Lean Kernel Arena's name-invalid-byte,
name-utf8-surrogate and nat-as-axiom-lit."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HEADER = [b'{"meta":{"format":{"version":"3.1.0"}}}']


def definition(name):
    """def NAME : Type := Prop"""
    return HEADER + [
        b'{"in":1,"str":{"pre":0,"str":"' + name + b'"}}',
        b'{"ie":0,"sort":0}', b'{"il":1,"succ":0}', b'{"ie":1,"sort":1}',
        b'{"def":{"all":[1],"hints":"opaque","levelParams":[],"name":1,"safety":"safe","type":1,"value":0}}']


def axiom_literal(name, literal):
    """axiom NAME : Type, def k : NAME := LITERAL"""
    return HEADER + [
        b'{"in":1,"str":{"pre":0,"str":"' + name + b'"}}', b'{"in":2,"str":{"pre":0,"str":"k"}}',
        b'{"il":1,"succ":0}', b'{"ie":0,"sort":1}',
        b'{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}',
        b'{"const":{"name":1,"us":[]},"ie":1}', b'{"ie":2,' + literal + b'}',
        b'{"def":{"all":[2],"hints":"opaque","levelParams":[],"name":2,"safety":"safe","type":1,"value":2}}']


CASES = [
    ("plain name", definition(b"foo"), None),
    ("name beyond ASCII", definition("α₁𝔸".encode()), None),
    ("escaped name", definition(rb"\u03b1"), None),
    ("byte FF in a name", definition(b"\xff"), "invalid UTF-8"),
    ("encoded surrogate in a name", definition(b"\xed\xa0\x80"), "invalid UTF-8"),
    ("escaped surrogate in a name", definition(rb"\ud800"), ""),
    ("numeral with Nat an axiom", axiom_literal(b"Nat", b'"natVal":"5"'), "needs the inductive type Nat"),
    ("string with String an axiom", axiom_literal(b"String", b'"strVal":"a"'), "needs the inductive type String"),
]


def main():
    binary = sys.argv[1]
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "case.ndjson"
        for what, lines, refusal in CASES:
            path.write_bytes(b"\n".join(lines) + b"\n")
            for setting in ({}, {"LEANOX_DIRECT": "0"}, {"LEANOX_KERNEL": "subst"}):
                r = subprocess.run([binary, "check", "-j", "1", path], capture_output=True,
                                   text=True, errors="replace", env={**os.environ, **setting})
                out = r.stdout + r.stderr
                ok = r.returncode == 0 if refusal is None else r.returncode in (1, 2) and refusal in out
                assert ok, f"{what} {setting}: exit {r.returncode}\n{out}"
    print(f"{len(CASES)} small exports accepted or refused as they should be")


main()
