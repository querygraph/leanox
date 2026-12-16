"""An abstract type constructor can hide recursion only in unsafe code."""
import os
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

from frontend_oracle import Frontend, Outputs

family = """module
public section
inductive Hidden (m : Type → Type) where
  | stop
  | step : Hidden m → Hidden m
  | suspend : (Unit → m (Hidden m)) → Hidden m
"""

with TemporaryDirectory() as tmp:
    root = Path(tmp)
    frontend = Frontend(sys.argv[1])
    outputs = Outputs(root)
    source = root / 'Hidden.lean'
    source.write_text(family)
    for side in (outputs.theirs, outputs.ours):
        frontend.compile(side, 'Hidden', source=source, leanox=side == outputs.ours,
                         expect_error='error: (kernel)', timeout=120)
        assert not (side / 'Hidden.olean').exists()

    # The step field has an induction hypothesis. The suspend field
    # contributes to the recursive flag but provides no hypothesis.
    # Arrays and lists supply nested recursors. Unfolding IO.Ref would
    # introduce an extra structure and a proof field in another universe.
    source.write_text(family.replace('inductive Hidden', 'unsafe inductive Hidden') + """
structure Links (α : Type) where
  parent : IO.Ref α
  children : Array (IO.Ref α)

unsafe inductive Tree where
  | mk (links : Links Tree)
""")
    outputs.check(frontend, 'Hidden', source=source, timeout=120)
    outputs.compare_modules(sys.argv[2], 1, ['Hidden'])
    for jobs in ('1', '8'):
        run([sys.argv[3], 'check', '-j', jobs, '-I', outputs.ours, '-I', frontend.installed,
             outputs.ours / 'Hidden.olean'], env=dict(os.environ, LEANOX_CACHE='off'), check=True)
