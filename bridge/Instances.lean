import Lean

open Lean Meta

-- The kernel interchange omits attribute extensions. Extract the names
-- and priorities separately, so native elaboration can index imported
-- instances without starting a Lean process.
run_meta do
  let env ← getEnv
  let mut lines := #[]
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless (`Init).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    if isClass env name || isStructure env name then
      let tag := if isClass env name then "class" else "structure"
      let fields := if isStructure env name then (getStructureFields env name).toList.map toString else []
      lines := lines.push (String.intercalate " " (tag :: toString name :: fields))
    if let some priority ← getInstancePriority? name then
      lines := lines.push s!"{priority} {name}"
  for line in lines.qsort (· < ·) do
    IO.println line
