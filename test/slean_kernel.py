"""Compare the pinned Lean and LeanOx frontends on slean's kernel fixtures."""
from pathlib import Path
from subprocess import check_output
import sys
from tempfile import TemporaryDirectory

from frontend_oracle import Frontend, Outputs

runner, repo = sys.argv[1:]
data = Path(repo).resolve() / 'crates/slean-kernel-lean/tests/data'
revision = check_output(['git', '-C', repo, 'rev-parse', '--short', 'HEAD'], text=True).strip()
print(f'slean {revision}', flush=True)

# A broken import on both sides cannot stand in for a kernel rejection.
accepted = ('queries', 'other_imports', 'unsafe_blocks', 'word_literals',
            'quot', 'unchecked_inductives')
rejected = ('add_decl', 'exceptions', 'mutual_block', 'big_name_number', 'heartbeats')

with TemporaryDirectory() as tmp:
    root = Path(tmp)
    frontend = Frontend(runner, root / 'front')
    for case in accepted + rejected:
        name = 'fast_kernel_' + case
        outputs = Outputs(root / case)
        error = ': error: (kernel)' if case in rejected else None
        lean, ox = outputs.check(frontend, name, source=data / (name + '.lean'),
                                 expect_error=error, timeout=600)
        print(f'{case} lean {lean:.1f}s leanox {ox:.1f}s same', flush=True)
