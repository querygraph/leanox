module
import all Lean.Compiler.FFI

open Lean.Compiler.FFI

-- Preserve whitespace, quoting and ROOT placeholders exactly. Emit only
-- decimal byte escapes inside each OCaml string literal.
private def literal (s : String) : String := Id.run do
  let mut out := "\""
  for b in s.toUTF8.data do
    let n := b.toNat
    let pad := if n < 10 then "00" else if n < 100 then "0" else ""
    out := out ++ "\\" ++ pad ++ toString n
  return out ++ "\""

public def main : IO Unit := do
  IO.println ("let target = Some " ++ literal System.Platform.target)
  let values := [getLeancExtraFlags (), getLeancInternalFlags (),
    getBuiltinInternalLinkerFlags (), getBuiltinLinkerFlags true, getBuiltinLinkerFlags false]
  IO.println ("let values = Some (" ++ String.intercalate ",\n" (values.map literal) ++ ")")
