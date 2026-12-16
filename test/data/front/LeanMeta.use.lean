import LeanMeta

open Lean Meta

#check incrementOuter
#print axioms incrementOuter

run_meta do
  let f ← incrementOuter
  for (x, y) in [(0, 42), (9, 1), (17, 25), (42, 0)] do
    let result := mkApp2 f (mkNatLit x) (mkNatLit y)
    unless ← isDefEq result (mkNatLit (x + 1)) do throwError "captured variable"
    logInfo m!"{x}, {y} gives {← whnf result}"
