module
import all Lean.Shell
import Lean.Elab.Frontend

/-- Run a trusted source file through the installed Lean shell in LeanOx. -/
public unsafe def LeanOx.run (args : List String) : IO UInt32 := do
  Lean.searchPathRef.set (← Lean.addSearchPathFromEnv [])
  Lean.enableInitializersExecution
  Lean.shellMain args { run := true }
