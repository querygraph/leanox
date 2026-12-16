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
    for (name, ns) in ← times.get do
      IO.println s!"{ns} {name}"
    return s!"{env.header.moduleNames.size} {env.constants.map₁.size} {loaded-start} {finished-loaded}"
