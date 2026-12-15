module
public import Lean.AddDecl

open Lean

private def describe (e : Kernel.Exception) : String :=
  match e with
  | .unknownConstant _ n => s!"unknown {n}"
  | .alreadyDeclared _ n => s!"duplicate {n}"
  | .declTypeMismatch env d actual =>
    s!"mismatch {d.getNames} {actual.dbgToString} {(d.getNames.map fun n => (env.find? n).isSome)}"
  | .declHasMVars _ n e => s!"metavariable {n} {e.dbgToString}"
  | .declHasFVars _ n e => s!"free {n} {e.dbgToString}"
  | .funExpected _ _ e => s!"function {e.dbgToString}"
  | .typeExpected _ _ e => s!"type {e.dbgToString}"
  | .thmTypeIsNotProp _ n e => s!"theorem {n} {e.dbgToString}"
  | .other msg => s!"other {msg}"
  | _ => "unexpected"

private def definition (name : Name) (safety : DefinitionSafety) (body : Expr) : DefinitionVal :=
  { name, safety, type := .sort 1, value := body, hints := .abbrev, levelParams := [] }

/-- Ask the pinned kernel which errors an environment extension returns.
A failed block must not leak its declarations into later checks. -/
public def kernelDeclarations (n : Nat) : IO String := do
  let env ← mkEmptyEnvironment
  let p := Expr.sort 0
  let t := Expr.sort 1
  let good := definition `good .safe p
  let u := definition `u .unsafe p
  let x := definition `x .partial (.const `y [])
  let y := definition `y .partial (.const `x [])
  let missing := Name.num `missing n
  let poly := Name.mkSimple s!"k{n}"
  let mvar := Expr.mvar ⟨.num `m n⟩
  let a := Expr.const `A []
  let big := Name.num `wide (2^64 + n)
  let next := Name.num `wide (2^64 + n + 1)
  let decls : List Declaration := [
    .axiomDecl { name := `A, levelParams := [], type := t, isUnsafe := false },
    .axiomDecl { name := `v, levelParams := [], type := a, isUnsafe := false },
    .axiomDecl { name := big, levelParams := [], type := t, isUnsafe := false },
    .axiomDecl { name := next, levelParams := [], type := t, isUnsafe := false },
    .axiomDecl { name := `wideVal, levelParams := [], type := .const big [], isUnsafe := false },
    .defnDecl { good with name := `wideBad, type := .const next [], value := .const `wideVal [] },
    .defnDecl { good with
      name := `f, type := .forallE `z a a .default, value := .lam `z a (.bvar 0) .default },
    .defnDecl { good with name := `g, type := a },
    .defnDecl { good with
      name := poly, levelParams := [`u], type := .sort (.succ (.param `u))
      value := .sort (.param `u), hints := .regular 1 },
    .defnDecl good,
    .defnDecl good,
    .axiomDecl { name := `missingType, levelParams := [], type := .const missing [], isUnsafe := false },
    .defnDecl (definition `err .safe t),
    .defnDecl (definition `lam .safe (.lam `arg t (.bvar 0) .implicit)),
    .defnDecl (definition `hasFree .safe (.fvar ⟨.num `x n⟩)),
    .defnDecl (definition `hasMeta .safe mvar),
    .defnDecl { good with name := `univ, type := .sort (.mvar ⟨`v⟩) },
    .defnDecl { good with name := `dup, levelParams := [`v, `v] },
    .defnDecl { good with name := `dup2, levelParams := [`z, `v, `v, `z], type := mvar },
    .thmDecl { name := `badThm, levelParams := [], type := p, value := p },
    .thmDecl { name := `metaThm, levelParams := [], type := p, value := mvar },
    .axiomDecl { name := `a, levelParams := [], type := p, isUnsafe := false },
    .axiomDecl { name := `b, levelParams := [], type := .const `a [], isUnsafe := true },
    .axiomDecl { name := `badType, levelParams := [], type := .const `b [], isUnsafe := true },
    .defnDecl { u with name := `badBoth, type := .const missing [], value := mvar },
    .defnDecl { u with name := `freeU, value := .fvar ⟨`w⟩ },
    .defnDecl (definition `unsafeBad .unsafe t),
    .defnDecl (definition `partialBad .partial t),
    .opaqueDecl { name := `opaqueBad, levelParams := [], type := t, value := t, isUnsafe := true },
    .defnDecl (definition `self .unsafe (.const `self [])),
    .defnDecl (definition `selfP .partial (.const `selfP [])),
    .defnDecl { u with name := `header, type := .const `header [] },
    .mutualDefnDecl [],
    .mutualDefnDecl [{ good with name := `s }],
    .mutualDefnDecl [u, x],
    .mutualDefnDecl [x, { y with type := .const `x [] }],
    .mutualDefnDecl [x, { y with levelParams := [`v] }],
    .mutualDefnDecl [x, { y with levelParams := [`v, `v], type := mvar }],
    .mutualDefnDecl [x, x],
    .mutualDefnDecl [x, { x with type := mvar }],
    .mutualDefnDecl [x, { y with value := mvar }],
    .mutualDefnDecl [{ x with value := t }, { y with value := mvar }],
    .mutualDefnDecl [x, { y with value := t }],
    .mutualDefnDecl [x, y],
    .mutualDefnDecl [definition `left .unsafe (.const `right []),
                     definition `right .unsafe (.const `left [])],
    .defnDecl u,
    .defnDecl (definition `usesU .safe (.const `u [])),
    .defnDecl (definition `usesUP .partial (.const `u [])),
    .defnDecl (definition `usesX .safe (.const `x [])),
    .defnDecl (definition `ux .unsafe (.const `x [])),
    .mutualDefnDecl [definition `pu .partial (.const `u [])],
    .mutualDefnDecl [definition `px .partial (.const `x [])]]
  let mut k := env.toKernelEnv
  let mut out := #[]
  for d in decls do
    match k.addDecl {} d with
    | .ok k' => k := k'; out := out.push "ok"
    | .error e => out := out.push (describe e)
  out := out.push s!"found {(k.find? poly).isSome}"
  -- The original environment shares no new declarations with k.
  match env.addDeclCore 0 0 (.defnDecl (definition `old .safe (.const `good []))) none with
  | .ok _ => return "leaked declaration"
  | .error e => return String.intercalate "\n" (out.push (describe e)).toList
