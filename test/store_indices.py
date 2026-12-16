"""An invalid index must never wrap onto the first field or binder."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys


# Both 0 and 1 select a well-typed value. Truncation to either would
# turn a loose variable into a successful check (Gruszka ad6a342).
selector = """{"in":1,"str":{"pre":0,"str":"pick"}}
{"ie":0,"sort":0}
{"ie":1,"forallE":{"name":0,"type":0,"body":0}}
{"ie":2,"forallE":{"name":0,"type":0,"body":1}}
{"ie":3,"bvar":INDEX}
{"ie":4,"lam":{"name":0,"type":0,"body":3}}
{"ie":5,"lam":{"name":0,"type":0,"body":4}}
{"def":{"name":1,"levelParams":[],"type":2,"value":5,"safety":"safe","hints":"opaque","all":[1]}}
"""
original = Path('data/eta-struct-major-and.ndjson').read_text()


def check_indices(path, jobs):
    command = [sys.argv[1], 'check', '-j', str(jobs), path]

    def check(source, code, message):
        path.write_text(source)
        result = run(command, text=True, capture_output=True)
        assert result.returncode == code and message in result.stderr, (source, result)

    check(original, 0, '0 errors')
    for key, first_invalid, error in (
        ('idx', 1 << 31, 'invalid projection index'),
        ('bvar', (1 << 25) - 1, 'bound variable range'),
    ):
        for index in (first_invalid, 1 << 32, (1 << 32) + 1):
            check(original.replace(f'"{key}":0', f'"{key}":{index}', 1), 2, error)

    # The reader reserves max_int. Smaller indices may still exceed
    # the 25-bit range stored in a term header.
    ocaml_max_int = sys.maxsize >> 1
    indices = [0, 1, 2]
    for bits in (16, 25, 32, 62, 64):
        indices.extend((1 << bits) + delta for delta in (-2, -1, 0, 1))
    for index in indices:
        source = selector.replace('INDEX', str(index))
        if index < 2:
            check(source, 0, '1 declarations, 0 errors')
        elif index < (1 << 25) - 1:
            check(source, 1, 'pick: loose bound variable')
        elif index < ocaml_max_int:
            check(source, 2, 'bound variable range')
        else:
            check(source, 2, 'leanox: line 5:')


with TemporaryDirectory() as tmp:
    for jobs in (1, 8):
        check_indices(Path(tmp) / 'indices.ndjson', jobs)
