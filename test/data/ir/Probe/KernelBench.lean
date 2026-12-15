module
public import Lean.Environment

open Lean

/-- Run independent environments on different domains. Each definition
after the first must resolve the preceding one in this environment. -/
private def chain (n : Nat) (ty : Expr) (body : Nat → Expr) : IO String := do
  let mut k := (← mkEmptyEnvironment).toKernelEnv
  for i in [:n] do
    let d := Declaration.defnDecl {
      name := .num `chain i, levelParams := [], type := ty, value := body i
      safety := .safe, hints := .abbrev }
    match k.addDeclCore 0 0 d none with
    | .ok k' => k := k'
    | .error _ => return s!"failed at {i}"
  return s!"{(k.find? (.num `chain (n - 1))).isSome}"

private def previous (i : Nat) := Expr.const (.num `chain (i - 1)) []

public def kernelChain (n : Nat) : IO String :=
  chain n (.sort 1) fun i => if i == 0 then .sort 0 else previous i

/-- A chain of identity functions. Both binders must be in scope
when checking the application of the previous function. -/
public def kernelBinders (n : Nat) : IO String :=
  let t := Expr.sort 1
  let ty := Expr.forallE `A t (.forallE `a (.bvar 0) (.bvar 1) .default) .implicit
  chain n ty fun i =>
    let use := if i == 0 then Expr.bvar 0 else
      .app (.app (previous i) (.bvar 1)) (.bvar 0)
    .lam `A t (.lam `a (.bvar 0) use .default) .implicit
