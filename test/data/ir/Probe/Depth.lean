module
public import Lean.AddDecl

open Lean

private def verdict {α : Type} : Except Kernel.Exception α → String
  | .ok _ => "ok"
  | .error .deepRecursion => "deep"
  | .error _ => "unexpected"

/-- Test the two checked entry points on the same environment. An
application in argument position descends one level. A telescope of
consecutive binders is checked at one level. -/
public def kernelDepth (n : Nat) : IO String := do
  let env ← mkEmptyEnvironment
  let p := Expr.sort 0
  let ax := fun name type => Declaration.axiomDecl {
    name, type, levelParams := [], isUnsafe := false }
  let arrow := fun t => Expr.forallE .anonymous p t .default
  let .ok env := env.addDeclCore 0 0 (ax `F (arrow p)) none | return "no F"
  let .ok env := env.addDeclCore 0 0 (ax `P p) none | return "no P"
  let k := env.toKernelEnv
  let nested := fun count => Declaration.defnDecl {
    name := .num `test n, levelParams := [], type := p, safety := .safe, hints := .abbrev
    value := Nat.repeat (Expr.app (.const `F [])) count (.const `P []) }
  let mut out := #[]
  for (depth, decl) in [(1, nested 15), (1, nested 16), (2, nested 16),
                        (0, nested n), (1, ax `tel (Nat.repeat arrow 48 p)),
                        (1152921504606846976, nested 0), (1, nested 1)] do
    out := out.push (verdict (k.addDeclCore 0 depth decl none))
    out := out.push (verdict (env.addDeclCore 0 depth decl none))
  -- Exposing the function type unfolds many definitions at one level.
  let mut chain := k
  let mut ty := arrow p
  for i in [:32] do
    let name := Name.num `Alias i
    let alias := Declaration.defnDecl {
      name, type := .sort 1, value := ty, levelParams := [], safety := .safe, hints := .abbrev }
    let .ok next := chain.addDeclCore 0 0 alias none | return "bad alias"
    chain := next
    ty := .const name []
  let .ok extended := chain.addDeclCore 0 0 (ax `G ty) none | return "no G"
  let app := Expr.app (.const `G []) (.const `P [])
  out := out.push (verdict (extended.addDeclCore 0 1 (ax `A app) none))
  return String.intercalate " " out.toList
