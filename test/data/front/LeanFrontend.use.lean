import Lean.Elab.Frontend

open Lean Elab

#eval show CoreM Unit from do
  let initial := Command.mkState (← getEnv) {} (← getOptions)
  let edit := fun suffix old =>
    let source := "def seedValue : Nat := 40\n" ++ suffix
    IO.processCommandsIncrementally (Parser.mkInputContext source "Edit.lean") {} initial old
  let first ← edit "def removedValue := seedValue + 1" none
  let broken ← edit "def resultValue : Nat := true" (some first)
  let fixed ← edit "def resultValue := seedValue + 2\nexample : resultValue = 42 := rfl" (some broken)
  unless !first.commandState.messages.hasErrors && broken.commandState.messages.hasErrors &&
         !fixed.commandState.messages.hasErrors do throwError "stale diagnostics"
  let env := fixed.commandState.env
  unless first.commandState.env.contains `removedValue && !env.contains `removedValue &&
         env.contains `resultValue do throwError "stale declaration"
  IO.println (first.commands.size, broken.commands.size, fixed.commands.size)
