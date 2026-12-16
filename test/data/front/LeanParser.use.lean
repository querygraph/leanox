import Lean.Parser

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let parse := Parser.runParserCategory env
  for (category, source) in [(`term, "fun α => α"), (`tactic, "exact h"),
                             (`command, "example (α : Type) (x : α) : α := x")] do
    let .ok parsed := parse category source | throwError "parse failed for {source}"
    unless parsed.reprint == some source do throwError "lost source text"
    IO.println parsed.getKind
  for (category, source) in [(`term, "fun x =>"), (`tactic, "exact h )")] do
    let .error _ := parse category source | throwError "accepted {source}"
