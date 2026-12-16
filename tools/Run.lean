module
import all Lean.Shell
import Lean.Elab.Frontend

namespace LeanOx

-- Only tokenize here. Lean's option processor owns validation, diagnostics,
-- early exits and option effects, including disabling postponed IR for --run.
private inductive Switch where
  | flag (code : Char)
  | param (code : Char)

private def aliases : List (String × Switch) :=
  [("help", .flag 'h'), ("version", .flag 'v'), ("short-version", .flag 'V'),
   ("githash", .flag 'g'), ("run", .flag 'r'), ("quiet", .flag 'q'),
   ("deps", .flag 'd'), ("stats", .flag 'a'), ("profile", .flag 'P'),
   ("o", .param 'o'), ("i", .param 'i'), ("c", .param 'c'), ("root", .param 'R'),
   ("trust", .param 't'), ("error", .param 'E'), ("plugin", .param 'p')]

-- Some internal codes accepted by ShellOptions.process have no short spelling.
private def longOptions := aliases ++
  [("features", .flag 'f'), ("stdin", .flag 'I'), ("src-deps", .flag 'O'),
   ("deps-json", .flag 'N'), ("json", .flag 'J'), ("setup", .param 'u'),
   ("print-prefix", .flag 'x'), ("print-libdir", .flag 'L'),
   ("load-dynlib", .param 'l')]

private def shortOptions : List (Char × Switch) :=
  ('D', .param 'D') :: aliases.map fun (_, sw) =>
    match sw with
    | .flag c | .param c => (c, sw)

private inductive Next where
  | more
  | argument (code : Char)
  | file

private abbrev Parsed := EIO UInt32 (Lean.ShellOptions × Next)

private def parameter (opts : Lean.ShellOptions) (code : Char) (arg : Option String) :
    Parsed := do
  match arg with
  | some value => return (← opts.process code (some value), .more)
  | none => return (opts, .argument code)

private def longOption (opts : Lean.ShellOptions) (body : String) : Parsed := do
  let key := (body.takeWhile (· != '=')).copy
  match longOptions.lookup key with
  | some (.param code) =>
    parameter opts code (if key == body then none else some (body.drop (key.length + 1)).copy)
  | some (.flag code) =>
    return (← opts.process (if key == body then code else '?') none, .more)
  | none => return (← opts.process '?' none, .more)

private def shortCluster (opts : Lean.ShellOptions) : List Char → Parsed
  | [] => pure (opts, .more)
  | c :: cs => do
    match shortOptions.lookup c with
    | some (.param code) => parameter opts code (if cs.isEmpty then none else some (.ofList cs))
    | some (.flag code) =>
      let next ← opts.process code none
      -- getopt leaves a partly consumed cluster at the head of argv.
      if next.run then return (next, if cs.isEmpty then .more else .file)
      shortCluster next cs
    | none => return (← opts.process '?' none, .more)

-- Lake passes the source before -o, -i and --setup. Collect operands
-- while scanning options. At --run the remaining argv is used verbatim.
private def parse (opts : Lean.ShellOptions) (files args : List String) :
    EIO UInt32 (Lean.ShellOptions × List String) := do
  match args with
  | [] => return (opts, files.reverse)
  | "--" :: rest => return (opts, files.reverse ++ rest)
  | token :: rest =>
    if token == "-" || !token.startsWith "-" then return ← parse opts (token :: files) rest
    let (next, pending) ← if token.startsWith "--" then
        longOption opts (token.drop 2).copy
      else shortCluster opts token.toList.tail
    match pending with
    | .file => return (next, args)
    | .argument code =>
      match rest with
      | value :: more => parse (← next.process code (some value)) files more
      | [] => return (← next.process code none, [])
    | .more =>
      if next.run then return (next, rest)
      parse next files rest

/-- Process frontend options on either side of the source file. --run ends option parsing. -/
public unsafe def shell (args : List String) : IO UInt32 := do
  Lean.searchPathRef.set (← Lean.addSearchPathFromEnv [])
  Lean.enableInitializersExecution
  match ← (parse {} [] args).toBaseIO with
  | .error status => return status
  | .ok (opts, files) => Lean.shellMain files opts

/-- Run a trusted source file with all subsequent arguments passed verbatim. -/
public unsafe def run (args : List String) : IO UInt32 :=
  shell ("--run" :: args)

end LeanOx
