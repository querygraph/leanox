# Full Mathlib v4.36.0 on Lean's front end on LeanOx, extending the
# verified 2,107-module comparison. Run from the leanox tree with
# PYTHONPATH=test. Paths are relative to the stage directory D.
from pathlib import Path
import subprocess, sys, shutil
from bootstrap_stage import import_graph, audit_partial
from mathlib import INSTALLED, sources
from frontend_oracle import Outputs
D = Path(sys.argv[1]); jobs = sys.argv[2]
m = D / 'm436'; lx = D / 'leanox' / '_build/default'
foreign = ['Aesop', 'Batteries', 'ImportGraph.Tools', 'LeanSearchClient', 'Plausible',
           'ProofWidgets.Component.FilterDetails', 'ProofWidgets.Component.HtmlDisplay',
           'ProofWidgets.Component.MakeEditLink', 'ProofWidgets.Component.OfRpcMethod',
           'ProofWidgets.Component.PenroseDiagram', 'ProofWidgets.Component.RefreshComponent',
           'ProofWidgets.Presentation.Expr', 'Qq']
roots = ['Mathlib', 'Mathlib.Data.Real.Basic', 'Mathlib.Basic.Complex.Basic', *foreign,
         'Mathlib.CategoryTheory.Category.Basic', 'Mathlib.Data.Nat.Prime.Basic', 'Mathlib.Topology.Basic',
         'Mathlib.Data.Fintype.Basic', 'Mathlib.LinearAlgebra.Matrix.Determinant.Basic',
         'Mathlib.Algebra.Polynomial.Basic', 'Mathlib.Analysis.Complex.Basic']
out = D / 'full'
tree = D / 'tree'
if not tree.exists():
    tree.mkdir(); sources(tree, m / 'src', m)
g = import_graph(tree, roots, INSTALLED, jobs=8)
print('Building', len(g), 'modules, free bytes', shutil.disk_usage(D).free, flush=True)
cmd = [sys.executable, '-B', 'test/mathlib.py', m / 'src', lx / 'tools/aot/checked/runner/aot_run.exe',
       lx / 'tools/compare_modules.exe', out, *roots, '--packages', m, '--extend', D / 'complete2107',
       '--jobs', jobs, '--audit-partial', lx / 'bin/main.exe']
status = subprocess.run(cmd).returncode
if status: sys.exit(status)
lib = subprocess.check_output(['lean', '--print-libdir'], text=True).strip()
audit_partial(g, set(g), Outputs(out), lx / 'bin/main.exe', lib, 16)
