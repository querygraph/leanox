module

public import Lean.Elab.Frontend

/-! Lean's own front end as a function the IR evaluator calls: it
compiles the file named by `LEANOX_FILE` as module `LEANOX_MODULE` to the
`.olean` named by `LEANOX_OLEAN`, printing the messages, as `lean -o`
does. -/

namespace Front

public unsafe def compile (_ : Nat) : IO String := do
  -- The driver lists all permitted imports. A source bootstrap cannot
  -- silently fill a missing module from the host toolchain.
  Lean.searchPathRef.set (← Lean.addSearchPathFromEnv [])
  Lean.enableInitializersExecution
  let some path ← IO.getEnv "LEANOX_FILE" | return "no LEANOX_FILE"
  let some olean ← IO.getEnv "LEANOX_OLEAN" | return "no LEANOX_OLEAN"
  let some modName ← IO.getEnv "LEANOX_MODULE" | return "no LEANOX_MODULE"
  let input ← IO.FS.readFile path
  let env? ← Lean.Elab.runFrontend input {} path modName.toName (oleanFileName? := some olean)
  return if env?.isSome then "" else "failed"

end Front
