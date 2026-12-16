"""Compare compiler flags and option initialization before and after import."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from frontend_oracle import Frontend, Outputs

# As in Mathlib.Tactic.TacticAnalysis, evalConst may fail in the file
# registering the option. Only the importing module can use its value.
probe = """
open Lean Elab Command
run_cmd do
  match unsafe (← getEnv).evalConst (Lean.Option Bool) (← getOptions) `checkInit with
  | .ok opt => logInfo m!"option value: {opt.get (← getOptions)}"
  | .error msg => logInfo msg
"""

with TemporaryDirectory() as tmp:
    root = Path(tmp)
    out = Outputs(root)
    frontend = Frontend(sys.argv[1])
    for name, header, expected in [
        ('LocalOption', '''module
public meta import Lean
public import Lean
public meta section
register_option checkInit : Bool := { defValue := true }
''', "cannot evaluate `[init]` declaration 'checkInit' in the same module"),
        ('UseOption', '''module
meta import LocalOption
import LocalOption
meta section
''', 'option value: false'),
    ]:
        src = root / (name + '.lean')
        src.write_text(header + probe)
        for directory in (out.theirs, out.ours):
            _, output = frontend.compile(directory, name, source=src, leanox=directory == out.ours,
                                         options=['autoImplicit=false', 'weak.checkInit=false'], timeout=180)
            assert output.strip() == expected, (name, output)
    out.compare_modules(sys.argv[2], 1, ['LocalOption', 'UseOption'])
