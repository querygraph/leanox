module
public import Lean.AddDecl

open Lean

private def context (ctx : LocalContext) : String :=
  ctx.foldl (fun s d =>
    let v := d.value? (allowNondep := true) |>.map Expr.dbgToString
    s!"{s} [{d.fvarId.name} {d.userName} {repr d.binderInfo} {d.type.dbgToString} {v}]") ""

private def describe (e : Kernel.Exception) : String :=
  match e with
  | .unknownConstant _ n => s!"unknown {n}"
  | .alreadyDeclared _ n => s!"duplicate {n}"
  | .declTypeMismatch env d actual =>
    s!"mismatch {d.getNames} {actual.dbgToString} {(d.getNames.map fun n => (env.find? n).isSome)}"
  | .declHasMVars _ n e => s!"metavariable {n} {e.dbgToString}"
  | .declHasFVars _ n e => s!"free {n} {e.dbgToString}"
  | .funExpected _ l e => s!"function{context l} {e.dbgToString}"
  | .typeExpected _ l e => s!"type{context l} {e.dbgToString}"
  | .invalidProj _ l e => s!"projection{context l} {e.dbgToString}"
  | .letTypeMismatch _ l n given expected =>
    s!"let{context l} {n} {given.dbgToString} {expected.dbgToString}"
  | .appTypeMismatch _ l e f a =>
    s!"app{context l} {e.dbgToString} {f.dbgToString} {a.dbgToString}"
  | .thmTypeIsNotProp _ n e => s!"theorem {n} {e.dbgToString}"
  | .interrupted => "interrupted"
  | .deterministicTimeout => "timeout"
  | .other msg => s!"other {msg}"
  | _ => "unexpected"

private def definition (name : Name) (safety : DefinitionSafety) (body : Expr) : DefinitionVal :=
  { name, safety, type := .sort 1, value := body, hints := .abbrev, levelParams := [] }

/-- A name with no components can be declared and used, even next to
names with a single empty or NUL-containing component. -/
public def kernelAnonymous (n : Nat) : IO String := do
  let mut k := (← mkEmptyEnvironment).toKernelEnv
  let a := definition .anonymous .safe (.sort 0)
  let empty := Name.str .anonymous ""
  let nul := Name.str .anonymous "\x00anonymous"
  let use := definition (.num `use n) .safe (.const .anonymous [])
  let mut out := #[]
  for d in [Declaration.defnDecl a,
            .axiomDecl { name := empty, levelParams := [], type := .sort 0, isUnsafe := false },
            .axiomDecl { name := nul, levelParams := [], type := .sort 0, isUnsafe := false },
            .defnDecl use, .defnDecl a] do
    match k.addDeclCore 0 0 d none with
    | .ok k' => k := k'; out := out.push "ok"
    | .error e => out := out.push (describe e)
  return String.intercalate " " out.toList

/-- The first axiom spends the task's one heartbeat. Check the same
limit again, then try unlimited, unchecked and larger limits. -/
public def kernelBudget (n : Nat) : IO String := do
  let env ← mkEmptyEnvironment
  let k := env.toKernelEnv
  let name := Name.num `budget n
  let d := Declaration.defnDecl (definition name .safe (.sort 0))
  let a := Declaration.axiomDecl {name, type := .sort 0, levelParams := [], isUnsafe := false}
  let result := fun {α : Type} (r : Except Kernel.Exception α) =>
    match r with
    | .ok _ => "ok"
    | .error e => describe e
  let tk ← IO.CancelToken.new
  let b := Declaration.axiomDecl {name := Name.num name 1, type := .sort 0,
                                  levelParams := [], isUnsafe := false}
  let out := [
    result (k.addDeclCore 1 0 a none),
    result (k.addDeclCore 1 0 b none),
    result (k.addDeclCore 1 0 d (some tk)),
    result (k.addDeclCore 0 0 d none),
    result (env.addDeclCore 1 0 d none),
    result (env.addDeclCore 1 0 d none false),
    result (env.addDeclCore 1000000000 0 d none)]
  return String.intercalate " " out

/-- An already set token interrupts type checking. Structural errors
can precede it, and the explicit unchecked API ignores the token. -/
public def kernelCancellation (n : Nat) : IO String := do
  let env ← mkEmptyEnvironment
  let k := env.toKernelEnv
  let token ← IO.CancelToken.new
  let a : AxiomVal := { name := `A, levelParams := [], type := .sort 0, isUnsafe := false }
  let d := Declaration.axiomDecl a
  let b := definition `B .safe (.sort 0)
  let x := Expr.fvar ⟨.num `x n⟩
  let f := Name.num `Family n
  let .ok k' := k.addDeclCore 0 0 d (some token) | return "fresh token failed"
  token.set
  let result := fun {α : Type} (r : Except Kernel.Exception α) =>
    match r with
    | .ok _ => "ok"
    | .error e => describe e
  let mut out := #[]
  for q in [d, .axiomDecl {a with type := .const `absent []}, .axiomDecl {a with type := x},
            .axiomDecl {a with levelParams := [`u,`u]}, .defnDecl b, .defnDecl {b with value := x},
            .mutualDefnDecl [{b with safety := .unsafe}], .mutualDefnDecl [], .quotDecl,
            .inductDecl [] 0 [{name := f, type := .sort 1, ctors := []}] false] do
    out := out.push (result (k.addDeclCore 0 0 q (some token)))
  out := out.push (result (env.addDeclCore 0 0 d (some token)))
  out := out.push (result (k'.addDeclCore 0 0 d (some token)))
  out := out.push (result (env.addDeclCore 0 0 d (some token) false))
  return String.intercalate "\n" out.toList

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
    .defnDecl { good with name := `undefined, type := .sort (.param `u) },
    .defnDecl { good with name := `arity, value := .const poly [] },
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
  -- Structural block requirements survive the explicit unchecked API.
  for d in [Declaration.mutualDefnDecl [], .mutualDefnDecl [good],
            .mutualDefnDecl [u], .defnDecl (definition `unchecked .safe t)] do
    match env.toKernelEnv.addDeclWithoutChecking d with
    | .ok _ => out := out.push "unchecked"
    | .error e => out := out.push (describe e)
  -- The original environment shares no new declarations with k.
  match env.addDeclCore 0 0 (.defnDecl (definition `old .safe (.const `good []))) none with
  | .ok _ => return "leaked declaration"
  | .error e => return String.intercalate "\n" (out.push (describe e)).toList

/-- A rejected term should carry the same local declarations in a query
and in a definition. Include a shadowed name and a dependent binder. -/
public def kernelDiagnostics (n : Nat) : IO String := do
  let env ← mkEmptyEnvironment
  let p := Expr.sort 0
  let t := Expr.sort 1
  let arg := Expr.lam `x t (.bvar 0) .implicit
  let sameName := Expr.lam `x t (.lam `x (.bvar 0) (.app (.bvar 1) (.bvar 0)) .default) .implicit
  let exprs : List Expr := [
    .app p p,
    .app arg t,
    .lam `a t (.app arg (.bvar 0)) .default,
    .lam `a t (.app arg t) .strictImplicit,
    sameName,
    .letE `wrong t t (.bvar 0) false,
    .letE `x t p (.app (.bvar 0) p) false,
    .proj `Missing 0 t,
    .lam `a t (.proj `Missing 0 (.bvar 0)) .default,
    .lam `a t (.lam `b (.bvar 0) (.forallE `bad (.bvar 0) t .default) .default) .default,
    .lam `a t (.lam `b (.bvar 0) (.forallE `bad t (.bvar 1) .default) .default) .default]
  let x : FVarId := ⟨.num `local n⟩
  let lctx := ({} : LocalContext).mkLocalDecl x `outside t
  let mut out := #[]
  for e in exprs ++ [.app (.fvar x) p] do
    match Kernel.check env lctx e with
    | .ok v => out := out.push v.dbgToString
    | .error err => out := out.push (describe err)
  for e in exprs do
    let d := Declaration.defnDecl (definition `bad .safe e)
    match env.toKernelEnv.addDecl {} d with
    | .ok _ => out := out.push "accepted"
    | .error err => out := out.push (describe err)
  return String.intercalate "\n" out.toList

/-- Unsafe inductives permit negative occurrences. The rest of the
kernel rules, including checking the field types, still apply. -/
public def kernelInductives (n : Nat) : IO String := do
  let env ← mkEmptyEnvironment
  let name := Name.num `Family n
  let family := Expr.const name []
  let t := Expr.sort 1
  let pi := fun dom body => Expr.forallE `x dom body .default
  let negative := pi (pi family (.sort 0)) family
  let invalid := pi (.app (.lam `x t (.sort 0) .default) t) family
  let mut out := #[]
  for ty in [family, negative, invalid, t] do
    for isUnsafe in [false, true] do
      let ctor := { name := Name.str name "mk", type := ty : Constructor }
      let d := Declaration.inductDecl [] 0 [{ name, type := t, ctors := [ctor] }] isUnsafe
      let k := env.toKernelEnv
      for result in [k.addDecl {} d, k.addDeclWithoutChecking d] do
        match result with
        | .ok k => out := out.push s!"{(k.find? ctor.name).map ConstantInfo.isUnsafe}"
        | .error (.other msg) =>
          out := out.push (if ty == t then msg else "rejected")
        | .error _ => out := out.push "rejected"
  return String.intercalate "\n" out.toList

/-- A rejected constructor sees the mutual types and the locals opened
during the kernel's traversal. No constructor is published. -/
public def kernelInductiveErrors (n : Nat) : IO String := do
  let k := (← mkEmptyEnvironment).toKernelEnv
  let p := Expr.sort 0
  let pi := fun name dom body => Expr.forallE name dom body .default
  let f := Declaration.axiomDecl {
    name := `F, type := pi `x p p, levelParams := [], isUnsafe := false }
  let .ok k := k.addDeclCore 0 0 f none | return "no F"
  let left := Name.num `Left n
  let right := Name.num `Right n
  let x := Expr.const left []
  let y := Expr.const right []
  let good : Constructor := ⟨.str left "first", pi `a y x⟩
  let later : Constructor := ⟨.str right "last", pi `b x y⟩
  let visible := fun (env : Kernel.Environment) =>
    [left, right, good.name, .str left "bad", later.name].map fun id => (env.find? id).isSome
  let mut results := #[]
  for arg in [x, Expr.bvar 0] do
    let invalid := Expr.app (.const `F []) arg
    let bad : Constructor := ⟨.str left "bad", pi `z y (pi `h invalid x)⟩
    let first : InductiveType := ⟨left, .sort 1, [good, bad]⟩
    let second : InductiveType := ⟨right, .sort 1, [later]⟩
    for isUnsafe in [false, true] do
      let d := Declaration.inductDecl [] 0 [first, second] isUnsafe
      for r in [k.addDeclCore 0 0 d none, k.addDeclWithoutChecking d] do
        match r with
        | .ok _ => results := results.push "accepted"
        | .error e@(.appTypeMismatch env ..) =>
          results := results.push s!"{visible env} {describe e}"
        | .error e => results := results.push (describe e)
  return String.intercalate "\n" (results.push s!"{visible k}").toList
