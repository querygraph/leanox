"""Check the shared examples by definitional equality in stock Lean."""
import json
import os
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

entries = {'grant', 'Access.canEdit', 'Access.review', 'Access.approvedTicket',
           'Access.permits', 'Access.requireEditor'}
constructors = {'none', 'some', 'denied', 'granted', 'single', 'both'}


def term(value):
    match value:
        case bool():
            return str(value).lower()
        case str() if value.isascii() and value.isdecimal() and str(int(value)) == value:
            return value
        case [('reader' | 'editor') as role, bool() as locked]:
            return f'(Access.Request.mk .{role} {term(locked)})'
        case [ctor, *args] if ctor in constructors:
            return '(' + ' '.join(['.' + ctor, *map(term, args)]) + ')'
        case _:
            raise ValueError(value)


def equation(line):
    name, args, result = json.loads(line)
    if name not in entries:
        raise ValueError(name)
    call = ' '.join([name, *map(term, args)])
    return f'example : {call} = {term(result)} := by rfl'


with TemporaryDirectory() as tmp:
    directory = Path(tmp).resolve()
    for module in ('Quota', 'Access'):
        run(['lean', '-o', directory / f'{module}.olean', f'{module}.lean'], check=True)
    rows = Path('parity.jsonl').read_text().splitlines()
    missing = entries - {json.loads(row)[0] for row in rows}
    if missing:
        raise ValueError(f'missing cases for {sorted(missing)}')
    source = directory / 'Check.lean'
    source.write_text('import Access\nimport Quota\n' + '\n'.join(map(equation, rows)) + '\n')
    run(['lean', source], env={**os.environ, 'LEAN_PATH': str(directory)}, check=True)
