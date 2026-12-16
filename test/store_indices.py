"""An invalid index must never wrap onto the first field or binder."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys


original = Path('data/eta-struct-major-and.ndjson').read_text()
with TemporaryDirectory() as tmp:
    path = Path(tmp) / 'indices.ndjson'
    for jobs in (1, 8):
        command = [sys.argv[1], 'check', '-j', str(jobs), path]
        path.write_text(original)
        run(command, capture_output=True, check=True)
        for key, first_invalid, error in (
            ('idx', 1 << 31, 'invalid projection index'),
            ('bvar', (1 << 25) - 1, 'bound variable range'),
        ):
            for index in (first_invalid, 1 << 32, (1 << 32) + 1):
                altered = original.replace(f'"{key}":0', f'"{key}":{index}', 1)
                assert altered != original
                path.write_text(altered)
                result = run(command, text=True, capture_output=True)
                assert result.returncode == 2 and error in result.stderr, (key, index, result)
