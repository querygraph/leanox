module
public import Lean.Environment

open Lean

/-- Run independent environments on different domains. Each definition
after the first must resolve the preceding one in this environment. -/
public def kernelChain (n : Nat) : IO String := do
  let mut k := (← mkEmptyEnvironment).toKernelEnv
  for i in [:n] do
    let value := if i == 0 then Expr.sort 0 else .const (.num `chain (i - 1)) []
    let d := Declaration.defnDecl {
      name := .num `chain i, levelParams := [], type := .sort 1, value
      safety := .safe, hints := .abbrev }
    match k.addDeclCore 0 0 d none with
    | .ok k' => k := k'
    | .error _ => return s!"failed at {i}"
  return s!"{(k.find? (.num `chain (n - 1))).isSome}"
