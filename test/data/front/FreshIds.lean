module

public import Lean.CoreM
meta import Lean.Parser.Module.Syntax
meta import Lean.Elab.Command

/-! Lean numbers fresh names from one counter per command, and the
compiler's join points follow those numbers. Elaborating this match
must take as many fresh names as Lean does. LeanOx once took eight
more: its budgeted comparison of two `have` terms paid for a type that
Lean saw as one pointer and LeanOx as two views of one imported
constant. -/

public section
open Lean Syntax

structure ImportRef extends Import where
  stx : TSyntax ``Parser.Module.import

run_cmd do Lean.logInfo m!"fresh before {(← Lean.Elab.Command.liftCoreM Lean.mkFreshId)}"

def headerToImportRefs (header : TSyntax ``Parser.Module.header) : Array ImportRef :=
  match header with
  | `(Parser.Module.header| $[module%$moduleTk]? $[prelude]? $imports*) =>
    imports.map fun
      | stx@`(Parser.Module.import|
          $[public%$publicTk]? $[meta%$metaTk]? import $[all%$allTk]? $n:ident) =>
        { module := n.getId
          importAll := allTk.isSome
          isExported := publicTk.isSome || moduleTk.isNone
          isMeta := metaTk.isSome
          stx := ⟨stx⟩ }
      | _ => { module := `illformedStx, stx := ⟨.missing⟩ }
  | _ => #[{ module := `illformedStx, stx := ⟨.missing⟩ }]

run_cmd do Lean.logInfo m!"fresh after {(← Lean.Elab.Command.liftCoreM Lean.mkFreshId)}"
