"""Measure cold and warm builds in the same process, with byte comparisons."""

import json
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time

from bench_modules import generate
from bench_native import workload


def benchmark(jobs, main, edited, *, flags=("--no-axioms",), updated=None):
    exe = "_build/default/bin/main.exe"
    args = ["-j", str(jobs), *flags, str(main)]
    text = edited.read_text()
    if updated is None:
        start = text.index("theorem sample500 ")
        updated = text[:start] + text[start:].replace(":= by rfl", ":= by exact Eq.refl (sequence500 24)", 1)
        # sequence500's argument is 20 + (500 mod 31) = 24.
        assert "sequence500 24 =" in updated
    assert updated != text
    with subprocess.Popen([exe, "serve", *args], text=True, stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as child:
        def request(op):
            start = time.perf_counter()
            print(json.dumps({"op": op}), file=child.stdin, flush=True)
            response = json.loads(child.stdout.readline())
            elapsed = time.perf_counter() - start
            if not response["ok"]:
                raise RuntimeError(response)
            return elapsed, response

        try:
            cold = []
            for _ in range(3):
                request("reset")
                elapsed, first = request("check")
                assert first["checked"] == first["declarations"]
                cold.append(elapsed)
            warm, edit = [], []
            for i in range(7):
                elapsed, result = request("check")
                assert result["parsed"] == result["elaborated"] == result["checked"] == 0
                warm.append(elapsed)
                edited.write_text(updated if i % 2 == 0 else text)
                elapsed, result = request("check")
                assert result["parsed"] == result["elaborated"] == result["checked"] == 1, result
                edit.append(elapsed)
            _, export = request("export")
            clean = subprocess.check_output([exe, "export", *args])
            if clean != export["ndjson"].encode():
                raise RuntimeError("export changed between clean and incremental builds")
            print(f'{first["files"]} source files, {first["declarations"]} declarations, {jobs} domains, fresh {statistics.median(cold):.6f}s, '
                  f'unchanged {statistics.median(warm):.6f}s, edit {statistics.median(edit):.6f}s')
        finally:
            child.stdin.close()
            edited.write_text(text)


if __name__ == "__main__":
    count = int(sys.argv[1])
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder)
        chunks = list(workload(1000))
        main = root / "Sequences.lean"
        client = root / "Client500.lean"
        project = generate(root)
        for jobs in [1, count]:
            # Put the edited command in the middle of both projects.
            main.write_text("".join(chunks))
            benchmark(jobs, project, client)
            benchmark(jobs, main, main)
