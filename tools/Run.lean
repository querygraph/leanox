module
import all Lean.Shell
import Lean.Elab.Frontend

namespace LeanOx

-- Only tokenize here. Lean's option processor owns validation, diagnostics,
-- early exits and option effects, including disabling postponed IR for --run.
private def flags : List (String × Char) :=
  [("help", 'h'), ("version", 'v'), ("short-version", 'V'), ("githash", 'g'),
   ("run", 'r'), ("stdin", 'I'), ("quiet", 'q'), ("deps", 'd'),
   ("src-deps", 'O'), ("deps-json", 'N'), ("json", 'J'), ("stats", 'a'),
   ("profile", 'P')]

private def parameters : List (String × Char) :=
  [("o", 'o'), ("i", 'i'), ("c", 'c'), ("root", 'R'), ("trust", 't'),
   ("setup", 'u'), ("error", 'E')]

private def option (token : String) : Char × Bool × Option String := Id.run do
  if token.startsWith "--" then
    let body := (token.drop 2).copy
    let key := (body.takeWhile (· != '=')).copy
    if let some code := parameters.lookup key then
      return (code, true, if key == body then none else some (body.drop (key.length + 1)).copy)
    return ((flags.lookup body).getD '?', false, none)
  let code := token.toList[1]?.getD '?'
  if "oicRtED".toList.contains code then
    return (code, true, if token.length == 2 then none else some (token.drop 2).copy)
  if token.length == 2 && "hvVgq".toList.contains code then
    return (code, false, none)
  return ('?', false, none)

private def parse (opts : Lean.ShellOptions) (args : List String) :
    EIO UInt32 (Lean.ShellOptions × List String) := do
  match args with
  | [] => return (opts, [])
  | "--" :: rest => return (opts, rest)
  | token :: rest =>
    if token == "-" || !token.startsWith "-" then return (opts, args)
    let (code, needsArg, inlineArg) := option token
    if needsArg && inlineArg.isNone then
      match rest with
      | value :: more => return ← parse (← opts.process code (some value)) more
      | [] => return (← opts.process code none, [])
    let next ← opts.process code inlineArg
    if next.run then return (next, rest)
    parse next rest

/-- Process frontend options before the source file. --run ends option parsing. -/
public unsafe def shell (args : List String) : IO UInt32 := do
  Lean.searchPathRef.set (← Lean.addSearchPathFromEnv [])
  Lean.enableInitializersExecution
  match ← (parse {} args).toBaseIO with
  | .error status => return status
  | .ok (opts, files) => Lean.shellMain files opts

/-- Run a trusted source file with all subsequent arguments passed verbatim. -/
public unsafe def run (args : List String) : IO UInt32 :=
  shell ("--run" :: args)

end LeanOx
