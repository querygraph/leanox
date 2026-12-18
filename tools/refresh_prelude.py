"""Rebuild all embedded Init snapshots together from the repository pin."""
import json
import os
from pathlib import Path
from subprocess import check_output
from tempfile import TemporaryDirectory


def refresh():
    os.environ['LEAN_ABORT_ON_PANIC'] = '1'
    pin = Path('lean-toolchain').read_text().strip()
    files = {'primitives.ndjson': check_output(['sh', 'tools/primitives.sh'])}
    previous = {'ndjson': b'', 'binders': b''}
    with TemporaryDirectory() as tmp:
        snapshot = Path(tmp) / 'snapshot.ndjson'
        for name, args in [('prelude', ['tools/prelude.sh']), ('loops', ['tools/loops.sh']),
                           ('ranges', ['tools/loops.sh', '--ranges'])]:
            data = check_output(['sh', *args])
            snapshot.write_bytes(data)
            binders = check_output(['lean', '--run', 'bridge/Binders.lean', 'Init', snapshot])
            for ext, full in [('ndjson', data), ('binders', binders)]:
                prefix = previous[ext]
                if not full.startswith(prefix):
                    raise ValueError(f'{name}.{ext} changed the preceding snapshot')
                files[f'{name}.{ext}'] = full[len(prefix):]
                previous[ext] = full
    files['instances.txt'] = check_output(['lean', 'bridge/Instances.lean'])
    for name in ['primitives.ndjson', 'prelude.ndjson']:
        lean = json.loads(files[name].partition(b'\n')[0])['meta']['lean']
        if pin != 'leanprover/lean4:v' + lean['version'] or lean['githash'] != check_output(
                ['lean', '--githash'], text=True).strip():
            raise ValueError(f'{name} does not match {pin}')
    for name, data in files.items():
        Path('lib', name).write_bytes(data)


if __name__ == '__main__':
    refresh()
