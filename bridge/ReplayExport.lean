/-
Independent diagnostic for Lean 4.36 export replay. Based on the kernel
checks in LeanChecker.checkExport. A string literal is not a constant
application, but kernel conversion of a literal can call String.ofList
and Char.ofNat. Replay the closure of those two declarations first.
The input declarations, including all proof terms, stay unchanged.
-/
import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts
import LeanExport.Parse

open Lean

private abbrev Constants := Std.HashMap Name ConstantInfo

private def splitLiterals (all : Constants) : Constants × Constants := Id.run do
  let mut later := all
  let mut first := {}
  let mut pending := [`Char.ofNat, `String.ofList]
  while !pending.isEmpty do
    let n :: tail := pending | break
    pending := tail
    let some c := later[n]? | continue
    later := later.erase n
    first := first.insert n c
    for dep in c.getUsedConstantsAsSet do
      if later.contains dep then pending := dep :: pending
    -- Lean recreates a mutual block as one declaration.
    if let .inductInfo ind := c then
      pending := ind.all ++ pending
  return (first, later)

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a Lean NDJSON export")
  let input ← IO.FS.withFile path .read fun h =>
    LeanExport.parseStream (.ofHandle h)
  let all := input.constMap
  -- Replay skips unsafe and partial definitions. Refuse such input
  -- so that a success always covers the full declaration map.
  for (n, c) in all do
    if c.isUnsafe || c.isPartial then throw (IO.userError s!"unsupported declaration {n}")
  -- The kernel creates all four quotient constants together.
  let generated := [`Quot.mk, `Quot.lift, `Quot.ind]
  let toCheck := generated.foldl (init := all) (·.erase ·)
  let (first, later) := splitLiterals toCheck
  unless first.size + later.size == toCheck.size do
    throw (IO.userError "invalid dependency partition")
  let empty ← Lean.mkEmptyEnvironment
  let base ← empty.toKernelEnv.replay first
  let env ← base.replay later
  for name in `Quot :: generated do
    if let some info := all[name]? then
      unless env.find? name == some info do
        throw (IO.userError s!"quotient constant mismatch at {name}")
  IO.println s!"Lean kernel replayed {first.size} literal dependencies and {later.size} remaining entries"
