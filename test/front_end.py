"""Compare frontend messages and declarations, then use both outputs in Lean."""
from pathlib import Path
from tempfile import TemporaryDirectory
import sys

from frontend_oracle import DATA, Frontend, Outputs

# Dependencies here are supplied by Lean on both sides. For chains
# built against the preceding LeanOx outputs see init_build.py.
fixtures = [
    ('Basics', []), ('InitUse', ['Inits']), ('Quot', []),
    ('Queries', []), ('Sat', []), ('Init.Prelude', []),
    ('LeanDeclaration', []), ('LeanDeriving', []), ('LeanTactics', []),
    ('LeanOmega', []), ('LeanGrind', []), ('LeanAllTactics', []), ('LeanMeta', []),
    ('LeanRoot', []), ('FreshIds', []),
]

with TemporaryDirectory() as tmp:
    tmp = Path(tmp)
    frontend = Frontend(sys.argv[1])
    for name, deps in fixtures:
        outputs = Outputs(tmp / name)
        for d in (outputs.ours, outputs.theirs):
            for dep in deps:
                frontend.compile(d, dep, leanox=False, source=DATA / f'{dep}.lean')
        source = DATA / f'{name}.lean'
        outputs.check(frontend, name, source=source if source.exists() else None, timeout=900)
        outputs.compare_modules(sys.argv[2], 1, [name])
        used = outputs.client(DATA / f'{name}.use.lean')
        assert used.count('\n') > 5, used

    # The runner can execute installed IR while the module search path
    # is empty. Only imports from the build itself may satisfy this file.
    frontend.installed_imports = False
    source = tmp / 'Missing.lean'
    source.write_text('import Init\n#check Nat\n')
    frontend.compile(tmp / 'empty', 'Missing', leanox=True, source=source,
                     expect_error="unknown module prefix 'Init'", timeout=90)
