import LeanExport.Basic

open Lean

-- Bootstrap only. Keep ordinary command output separate from the export.
unsafe def main (args : List String) : IO UInt32 := do
  let file :: output :: roots := args | throw <| IO.userError "missing source or output"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let input ← IO.FS.readFile file
  let mod := (System.FilePath.mk file).fileStem.getD "Main" |>.toName
  let some env ← Elab.runFrontend input {} file mod
    | return 1
  let names ← if roots.isEmpty then
      pure <| env.constants.map₂.toList.filterMap fun (n,d) =>
        if d.isUnsafe || n.isInternal then none else some n
    else roots.mapM fun s => do
      let n := s.toName
      let some d := env.find? n | throw <| IO.userError s!"unknown declaration {n}"
      if d.isUnsafe then throw <| IO.userError s!"unsafe declaration {n}"
      pure n
  if names.isEmpty then throw <| IO.userError "no safe declarations to check"
  let out ← IO.FS.Handle.mk output .write
  IO.withStdout (.ofHandle out) <| LeanExport.dumpEnv env (some names)
  out.flush
  return 0
