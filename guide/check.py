#!/usr/bin/env python3
"""Run every command of the guide and compare what it prints with what the guide says.

    guide/check.py PACKAGE [--write]

PACKAGE is an unpacked release. The chapters follow one another in one folder. A block marked `console` has commands
after `$ ` and what they print; any other block with a second word is the file that the reader writes there. --write puts
the real output in the guide. Needs elan, and runs without LeanOx's cache.
"""
import os
import pathlib
import re
import shlex
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
BLOCK = re.compile(r"^```(\w+)(?: (\S+))?\n(.*?)^```$", re.S | re.M)
STEP = re.compile(r"^(?:[✔⚠ℹ] \[\d+/\d+\]|warning: .*manifest|info: ).*\n?", re.M)


def plain(text):
    """What a run prints without what differs from one to the next: times, cores, the order of axioms."""
    text = re.sub(r"\b\d+(\.\d+)?(s|ms)\b", "TIME", text)
    text = re.sub(r"max domains \d+", "max domains N", text)
    lines = [line.strip() for line in text.strip().splitlines()]
    return sorted(line for line in lines if line.startswith("disallowed")), \
        [line for line in lines if not line.startswith("disallowed")]


def chapter(path, home, env, at, write):
    text, bad = path.read_text(), 0

    def block(m):
        nonlocal at, bad
        kind, name, body = m.groups()
        if kind != "console":
            if name:
                (at / name).write_text(body)
            return m[0]
        out = []
        for part in re.split(r"^\$ ", body, flags=re.M)[1:]:
            command, _, said = part.partition("\n")
            words = shlex.split(command)
            if words[0] == "cd":
                at = at / words[1]
                real = ""
            else:
                # The exit status of the command before, for `echo "exit status $?"`.
                done = subprocess.run(["sh", "-c", f"(exit {env['LAST']}); {command}"], cwd=at, env=env,
                                      stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
                env["LAST"] = str(done.returncode)
                real = STEP.sub("", done.stdout)
                for place, short in ((f"{at}/", ""), (f"{home}/", ""), (os.path.expanduser("~"), "~")):
                    real = real.replace(place, short)
            if plain(real) != plain(said):
                bad += 1
                if not write:
                    print(f"  {command}\n    the guide: {said!r}\n    really:    {real!r}")
                said = real.strip("\n") + "\n" if real.strip() else ""
            out.append(f"$ {command}\n{said}")
        return f"```console\n{''.join(out)}```"

    new = BLOCK.sub(block, text)
    if write and new != text:
        path.write_text(new)
    print(f"{path.name}: {bad} {'changed' if write else 'different'}")
    return bad, at


def main():
    write = "--write" in sys.argv
    package = pathlib.Path(next(a for a in sys.argv[1:] if a != "--write")).resolve()
    with tempfile.TemporaryDirectory() as tmp:
        home = pathlib.Path(tmp).resolve()
        # The guide's own package is the Mac's; elsewhere its name stands for the one given.
        (home / "leanox-0.3.3-macos-arm64").symlink_to(package)
        env = {**os.environ, "PATH": f"{package}/bin:{os.environ['PATH']}", "LEANOX_CACHE": "off", "LAST": "0"}
        bad, at = 0, home
        for path in sorted(HERE.glob("[1-9]-*.md")):
            different, at = chapter(path, home, env, at, write)
            bad += different
    sys.exit(1 if bad and not write else 0)


main()
