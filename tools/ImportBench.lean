module
public import Lean

open Lean

/- The profiling process exits after one import. Wrap only the callbacks
   already registered at startup and keep their original order and state. -/
private def traceImports (times : IO.Ref (Array (Name × Nat))) : IO Unit := do
  persistentEnvExtensionsRef.modify fun exts => exts.map fun ext =>
    { ext with addImportedFn := fun entries ctx => do
        let start ← IO.monoNanosNow
        let result ← ext.addImportedFn entries ctx
        let elapsed := (← IO.monoNanosNow) - start
        times.modify (·.push (ext.name, elapsed))
        return result }

/- Replay the upstream scoped loop on the same imported arrays, after
   finalization. Keep scope handling but replace the extension's conversion
   and global insertion with identity and counting. No real handler runs
   twice, and the resulting control state never enters the environment. -/
private def traceTraversal (env : Environment) : IO Unit := do
  let counter : ScopedEnvExtension.Descr EnvExtensionEntry EnvExtensionEntry Nat := {
    mkInitial := pure 0
    ofOLeanEntry := fun _ e => pure e
    toOLeanEntry := id
    addEntry := fun n _ => n + 1
  }
  for ext in ← scopedEnvExtensionsRef.get do
    let state := ext.ext.toEnvExtension.getState (asyncMode := .sync) env
    let entries := state.importedEntries
    let total := entries.foldl (fun n es => n + es.size) 0
    let start ← IO.monoNanosNow
    let result ← ScopedEnvExtension.addImportedFn counter entries {env, opts := {}}
    let elapsed := (← IO.monoNanosNow) - start
    let some top := result.stateStack.head? | throw <| IO.userError "empty scope stack"
    IO.println s!"loop {elapsed} {top.state} {total} {ext.ext.name}"

/- Measure the two phases of Lean.importModules on the imports of a
   compiled lakefile. Use a fresh process per measurement because
   importing can run module initializers. -/
public unsafe def benchImport (path mode : String) : IO String := do
  searchPathRef.set (← addSearchPathFromEnv [])
  enableInitializersExecution
  let (config, _) ← readModuleData path
  let times ← IO.mkRef #[]
  let loadExts ← match mode with
    | "core" => pure false
    | "extensions" => pure true
    | "profile" => do traceImports times; pure true
    | _ => throw <| IO.userError s!"unknown import mode {mode}"
  withImporting do
    let start ← IO.monoMsNow
    let (_, state) ← importModulesCore config.imports |>.run
    let loaded ← IO.monoMsNow
    let env ← finalizeImport state config.imports {} 1024 false loadExts
    let finished ← IO.monoMsNow
    if mode == "profile" then traceTraversal env
    for (name, ns) in ← times.get do
      IO.println s!"{ns} {name}"
    return s!"{env.header.moduleNames.size} {env.constants.map₁.size} {loaded-start} {finished-loaded}"
