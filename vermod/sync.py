"""Import a reviewed Vermod shared/ tree or check a snapshot offline."""
from hashlib import sha256
import json
from pathlib import Path
from subprocess import check_output
import sys


def check(files):
    for path, digest in files.items():
        if not Path(path).is_file() or sha256(Path(path).read_bytes()).hexdigest() != digest:
            sys.exit(f'Vermod input changed: {path}')


def update(repo, rev, previous):
    def git(*args):
        return check_output(['git', '-C', repo, *args])

    commit = git('rev-parse', '--verify', '--end-of-options', rev + '^{commit}').decode().strip()
    tree = commit + ':shared'
    blobs = {}
    for item in git('ls-tree', '-r', '-z', tree).decode().split('\0'):
        if not item:
            continue
        meta, path = item.split('\t', 1)
        dest = Path(path)
        if (not meta.startswith('100644 blob ') or dest.resolve() != Path.cwd() / dest
                or dest.is_absolute() or '..' in dest.parts or '.git' in dest.parts):
            sys.exit(f'unexpected bundle path: {path}')
        data = git('cat-file', 'blob', meta.split()[2])
        if path not in previous and dest.exists() and dest.read_bytes() != data:
            sys.exit(f'conflicting local file: {path}')
        blobs[path] = data
    if not blobs or previous.keys() - blobs.keys():
        sys.exit('empty tree or removed inputs, migrate explicitly')
    for path, data in blobs.items():
        dest = Path(path)
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
    return dict(commit=commit, files={p: sha256(b).hexdigest() for p, b in blobs.items()})


if __name__ == '__main__':
    lock = Path('vermod.lock')
    files = json.loads(lock.read_bytes())['files'] if lock.exists() else {}
    check(files)
    if len(sys.argv) == 3:
        snapshot = update(*sys.argv[1:], files)
        lock.write_text(json.dumps(snapshot, indent=2, sort_keys=True) + '\n')
    elif len(sys.argv) != 1 or not files:
        sys.exit('usage: sync.py [VERMOD_CHECKOUT REVISION]')
    else:
        print(f'{len(files)} Vermod inputs match {lock}')
