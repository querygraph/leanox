"""Run one host adapter against an ordered JSONL oracle, withholding answers."""
import json
from pathlib import Path
from subprocess import PIPE, run
import sys


def encode(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, allow_nan=False,
                      separators=(',', ':'))


def cases(lines):
    calls, expected = [], []
    for i, line in enumerate(lines, 1):
        row = json.loads(line)
        if not (isinstance(row, list) and len(row) == 3 and
                isinstance(row[0], str) and isinstance(row[1], list)):
            raise ValueError(f'bad fixture row {i}')
        calls.append(encode(row[:2]) + '\n')
        expected.append(encode(row[2]))
    if not calls:
        raise ValueError('empty fixture')
    return ''.join(calls), expected


def compare(expected, lines):
    if len(lines) != len(expected):
        raise ValueError(f'expected {len(expected)} results, received {len(lines)}')
    for i, (want, line) in enumerate(zip(expected, lines), 1):
        actual = encode(json.loads(line))
        if actual != want:
            raise ValueError(f'row {i}: expected {want}, got {actual}')


if __name__ == '__main__':
    if len(sys.argv) < 3:
        sys.exit('usage: compare.py CASES.jsonl PROGRAM [ARG ...]')
    data, expected = cases(Path(sys.argv[1]).read_text(encoding='utf-8').splitlines())
    result = run(sys.argv[2:], input=data, stdout=PIPE,
                 encoding='utf-8', check=True)
    compare(expected, result.stdout.splitlines())
    print(f'{len(expected)} cases matched')
