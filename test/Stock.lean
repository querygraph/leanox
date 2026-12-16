import Lean.Environment

open Lean

-- Compare the signature against the official binary independently of
-- the replay of our implementation. Universe and binder names can differ.
private structure Interface where
  path : System.FilePath
  imports : Array Import
  constants : NameMap ConstantInfo

private def indexConstants (m : ModuleData) : NameMap ConstantInfo :=
  m.constants.foldl (fun acc c => acc.insert c.name c) {}

-- Read each public compact region once, even for a module with
-- hundreds of signatures.
private def readInterface (path : System.FilePath) : IO Interface := do
  let (m, _) ← readModuleData path
  unless m.isModule do throw (IO.userError s!"expected a module in {path}")
  return ⟨path, m.imports, indexConstants m⟩

private def signature (m : Interface) (id : Name) : IO ConstantInfo := do
  let some c := m.constants.find? id | throw (IO.userError s!"missing {id} in {m.path}")
  return c

-- Keep the default comparison strict. Opt in per signature when the
-- elaborators produce different presentations of the same universe.
private def normalizeUniverses (e : Expr) : Expr :=
  e.replace fun
    | .const n us => some (.const n (us.map Level.normalize))
    | .sort u => some (.sort u.normalize)
    | _ => none

-- Leanox specializes natural addition during elaboration. Permit just
-- this closed dictionary application, after the reference kernel has
-- verified its conversion. Keep all other block metadata and rule
-- structure subject to exact comparison.
private def specializeNatAdd (env : Environment) : Expr → Expr := Id.run do
  let nat := mkConst ``Nat
  let dict := mkApp2 (mkConst ``instHAdd [.zero]) nat (mkConst ``instAddNat)
  let add := mkApp4 (mkConst ``HAdd.hAdd [.zero, .zero, .zero]) nat nat nat dict
  let direct := mkConst ``Nat.add
  unless Kernel.isDefEqGuarded env {} add direct do return id
  return fun (e : Expr) => e.replace fun t => if t == add then some direct else none

private def compareSignature (out original : Interface) (name : Name) (levels := false)
    (conversion : Option Environment := none) (specialize : Expr → Expr := id) : IO Unit := do
  let x ← signature out name
  let y ← signature original name
  unless out.imports == original.imports && ConstantKind.ofConstantInfo x == ConstantKind.ofConstantInfo y &&
      x.isUnsafe == y.isUnsafe && x.isPartial == y.isPartial && x.levelParams.length == y.levelParams.length do
    throw (IO.userError s!"module header or declaration kind differs for {name}")
  let ty := y.type.instantiateLevelParams y.levelParams (x.levelParams.map mkLevelParam)
  let note ← if x.type == ty then pure ""
    else if x.type == specialize ty then pure " after kernel-checked specialization"
    else if levels && normalizeUniverses x.type == normalizeUniverses ty then
      pure " after universe normalization"
    else if let some env := conversion then do
      for t in [x.type, ty] do
        let .ok _ := Kernel.check env {} t | throw (IO.userError s!"invalid type for {name}")
      unless Kernel.isDefEqGuarded env {} x.type ty do
        throw (IO.userError s!"{x.type} differs from {ty}")
      pure " by kernel conversion"
    else throw (IO.userError s!"{x.type} differs from {ty}")
  let rec binders : Expr → List BinderInfo
    | .forallE _ _ t bi => bi :: binders t
    | _ => []
  unless binders x.type == binders ty do throw (IO.userError s!"binder kind differs for {name}")
  IO.println s!"{name} matches the official module signature{note}"

private def full (file : System.FilePath) : IO ModuleData := do
  let parts ← readModuleDataParts #[file, file.addExtension "server", file.addExtension "private"]
  let some (m, _) := parts.back? | throw (IO.userError s!"missing private part of {file}")
  return m

private def value (m : ModuleData) (id : Name) : IO Expr := do
  let some c := m.constants.find? (·.name == id) | throw (IO.userError s!"missing {id}")
  let some v := c.value? | throw (IO.userError s!"missing body of {id}")
  return v

-- Two decision trees can split their arguments in different orders.
-- Compare every constructor combination at symbolic field values. Keep
-- ordinary parameters and each constructor's dependent fields abstract.
private def freshArg (ctx : LocalContext) (n : Name) (dom : Expr) : LocalContext × Expr :=
  let id : FVarId := ⟨Name.num `arg ctx.numIndices⟩
  (ctx.mkLocalDecl id n dom, mkFVar id)

-- Also split enum fields such as the sign of an infinity when the two
-- trees scrutinize them at different points. Preserve dependent fields.
private partial def applyFields (env : Environment) (ctx : LocalContext) (ty e : Expr)
    (path : List Name) : List (LocalContext × Expr × List Name) := Id.run do
  match ty with
  | .forallE n dom rest _ =>
    if let .const id [] := dom then
      if let some (.inductInfo ind) := env.find? id then
        if ind.numParams == 0 && ind.numIndices == 0 && !ind.ctors.isEmpty &&
            ind.ctors.all (fun k => match env.find? k with
              | some (.ctorInfo c) => c.numFields == 0
              | _ => false) then
          return ind.ctors.flatMap fun k =>
            let x := mkConst k
            applyFields env ctx (rest.instantiate1 x) (mkApp e x) (k :: path)
    let (ctx, x) := freshArg ctx n dom
    return applyFields env ctx (rest.instantiate1 x) (mkApp e x) path
  | _ => return [(ctx, e, path)]

private partial def compareCases (env : Environment) (family : Name)
    (ctx : LocalContext) (ty left right : Expr) (path : List Name) : IO Nat := do
  -- Expose function aliases such as DecidableEq before enumerating
  -- the inputs. Keep the result type intact after the first split.
  let ty ← if path.isEmpty && !ty.isForall then do
    let .ok t := Kernel.whnf env ctx ty | throw (IO.userError "cannot expose case arguments")
    pure t
  else pure ty
  match ty with
  | .forallE n dom rest _ =>
    if dom == mkConst family then
      let some (.inductInfo ind) := env.find? family | throw (IO.userError "expected an inductive")
      unless ind.numParams == 0 && ind.numIndices == 0 && !ind.ctors.isEmpty do
        throw (IO.userError "expected a nonempty unparameterized family")
      let mut count := 0
      for ctor in ind.ctors do
        let some (.ctorInfo c) := env.find? ctor | throw (IO.userError "missing constructor")
        for (sub, x, trail) in applyFields env ctx c.type (mkConst ctor) (ctor :: path) do
          count := count + (← compareCases env family sub (rest.instantiate1 x)
            (mkApp left x) (mkApp right x) trail)
      return count
    else
      let (ctx, x) := freshArg ctx n dom
      compareCases env family ctx (rest.instantiate1 x) (mkApp left x) (mkApp right x) path
  | _ =>
    if path.isEmpty then throw (IO.userError s!"no arguments of type {family}")
    for e in [left, right] do
      let .ok actual := Kernel.check env ctx e | throw (IO.userError "invalid case expression")
      unless Kernel.isDefEqGuarded env ctx actual ty do throw (IO.userError "case type mismatch")
    unless Kernel.isDefEqGuarded env ctx left right do
      throw (IO.userError s!"results not definitionally equal for {path.reverse}")
    return 1

private def specializeBlock (env : Environment) (c : ConstantInfo) : ConstantInfo := Id.run do
  let rewrite := specializeNatAdd env
  match c with
  | .ctorInfo v => return .ctorInfo { v with type := rewrite v.type }
  | .recInfo v =>
    return .recInfo { v with
      type := rewrite v.type
      rules := v.rules.map fun r => { r with rhs := rewrite r.rhs } }
  | _ => return c

-- For case analysis on a newly defined datatype, identify only the
-- same closed inductive block in both modules. Compare the entire
-- recursor, including its computation rules, before using the reference
-- environment to reduce either side. A local alias must still expand.
private def sharedFamily (env : Environment) (m : ModuleData) (family : Name) : IO (List Name) := do
  unless m.constNames.contains family do return []
  let some (.inductInfo ind) := env.find? family | throw (IO.userError s!"missing family {family}")
  unless ind.all == [family] && !ind.isNested && !ind.isUnsafe do
    throw (IO.userError s!"unsupported local family {family}")
  let names := (family ++ `rec) :: family :: ind.ctors
  for name in names do
    let some c := m.constants.find? (·.name == name) | throw (IO.userError s!"missing {name}")
    let some ref := env.find? name | throw (IO.userError s!"missing reference {name}")
    unless ref == c || specializeBlock env ref == c do throw (IO.userError s!"inductive block differs at {name}")
    let rules := match c with
      | .recInfo r => r.rules.map (·.rhs)
      | _ => []
    for e in c.type :: rules do
      for dep in e.getUsedConstants do
        if m.constNames.contains dep && !names.contains dep then
          throw (IO.userError s!"local dependency {dep} of {name}")
  return names

-- A matcher helper and a recursor can give definitionally equal terms.
-- Compare in the installed module so the kernel can unfold its helpers.
-- Expand local definitions on the generated side before using Lean's
-- environment. In particular divCore must never silently resolve to the
-- installed implementation while comparing the generated division.
private partial def expandLocal (m : ModuleData) (shared : List Name) (e : Expr) (seen : List Name := []) : IO Expr := do
  let mut result := e
  for id in e.getUsedConstants do
    if !m.constNames.contains id || shared.contains id then continue
    if seen.contains id then throw (IO.userError s!"cyclic dependency on {id}")
    let some d := m.constants.find? (·.name == id)
      | throw (IO.userError s!"missing local dependency on {id}")
    let rhs ← match d with
      | .defnInfo info => pure info.value
      | .thmInfo info => pure info.value
      | _ => throw (IO.userError s!"unsupported local dependency on {id}")
    let body ← expandLocal m shared rhs (id :: seen)
    result := result.replace fun
      | .const k us => if k == id then some (body.instantiateLevelParams d.levelParams us) else none
      | _ => none
  return result

-- An if-let with a catch-all can compile to Lean's sparse matcher.
-- For a final argument of type Option α → β, build a proof of
-- equality for the full applications via congrArg and funext. The
-- kernel checks both alternatives, with a symbolic payload for some.
private def compareOptionCallback (env : Environment) (ty left right : Expr) : IO Unit := do
  let .app f x := left | throw (IO.userError "expected an application")
  let .app _ y := right | throw (IO.userError "expected an application")
  let .ok arrow := Kernel.check env {} x | throw (IO.userError "invalid callback")
  let .forallE _ opt result _ := arrow | throw (IO.userError "expected a function")
  unless opt.isAppOfArity ``Option 1 && !result.hasLooseBVars do
    throw (IO.userError "expected a nondependent Option callback")
  let α := opt.appArg!
  let one := Level.succ .zero
  let lam := fun dom body => mkLambda `a .default dom body
  let eq := fun t a b => mkApp3 (mkConst ``Eq [one]) t a b
  let refl := fun a => mkApp2 (mkConst ``Eq.refl [one]) result (mkApp x a)
  let motive := lam opt (eq result (mkApp x (mkBVar 0)) (mkApp y (mkBVar 0)))
  let onNone := refl (mkApp (mkConst ``Option.none [.zero]) α)
  let onSome := lam α (refl (mkApp2 (mkConst ``Option.some [.zero]) α (mkBVar 0)))
  let cases := mkApp4 (mkConst ``Option.rec [.zero, .zero]) α motive onNone onSome
  let ext := mkApp5 (mkConst ``funext [one, one]) opt (lam opt result) x y cases
  let proof := mkApp6 (mkConst ``congrArg [one, one]) arrow ty x y f ext
  let .ok actual := Kernel.check env {} proof | throw (IO.userError "invalid callback equality")
  unless Kernel.isDefEqGuarded env {} actual (eq ty left right) do
    throw (IO.userError "application equality does not match the two bodies")

private def compareDefEq (out original mod : String) (names : List String) (cases : Option Name := none)
    (callback := false) (family : Option Name := none) : IO Environment := do
  initSearchPath (← findSysroot)
  unless (← findOLean mod.toName) == (original : System.FilePath) do
    throw (IO.userError s!"unexpected reference module for {mod}")
  let env ← importModules #[{module := mod.toName}] {}
  let x ← full out
  -- Conversion of a definition returning a local structure requires
  -- the same independent comparison of the complete inductive block.
  let shared ← match family <|> cases with
    | some family => sharedFamily env x family
    | none => pure []
  if family.isSome && shared.isEmpty then throw (IO.userError "expected a local inductive block")
  for name in names do
    let some c := x.constants.find? (·.name == name.toName)
      | throw (IO.userError s!"missing {name}")
    let some d := env.find? c.name | throw (IO.userError s!"missing reference {name}")
    let some w := d.value? | throw (IO.userError s!"missing reference body of {name}")
    let v ← expandLocal x shared (← value x c.name)
    let .ok actual := Kernel.check env {} v | throw (IO.userError s!"invalid expanded body of {name}")
    let expected ← if shared.isEmpty then pure c.type else expandLocal x shared c.type
    unless Kernel.isDefEqGuarded env {} actual expected do
      throw (IO.userError s!"expanded type mismatch for {name}")
    let w := w.instantiateLevelParams d.levelParams (c.levelParams.map mkLevelParam)
    if callback then
      compareOptionCallback env c.type v w
      IO.println s!"{name} equals the official definition by Option cases and funext"
    else if let some family := cases then
      let count ← compareCases env family {} c.type v w []
      IO.println s!"{name} agrees in all {count} constructor combinations"
    else
      unless Kernel.isDefEqGuarded env {} v w do
        throw (IO.userError s!"body of {name} is not definitionally equal")
      IO.println s!"{name} is definitionally equal to the official definition"

  return env

-- The outer body must use the right private helper. Compare its
-- telescope independently, since the two producers use different
-- recursors to implement the helper itself.
private def compareHelper (out original : Interface) (mod name : String) : IO Unit := do
  let id := mkPrivateNameCore mod.toName (name.toName ++ `go)
  let inspect (visible : Interface) : IO ConstantInfo := do
    let path := visible.path
    for (name, _) in visible.constants do
      if privateToUserName name == privateToUserName id then
        throw (IO.userError s!"public helper {id} in {path}")
    let some c := (← full path).constants.find? (·.name == id)
      | throw (IO.userError s!"missing {id} in {path}")
    return c
  let x ← inspect out
  let y ← inspect original
  unless x.isDefinition && y.isDefinition && x.levelParams.length == y.levelParams.length do
    throw (IO.userError s!"unexpected declaration kind or universe arity for {id}")
  let ty := y.type.instantiateLevelParams y.levelParams (x.levelParams.map mkLevelParam)
  let rec binders : Expr → List BinderInfo
    | .forallE _ _ t bi => bi :: binders t
    | _ => []
  unless x.type == ty && binders x.type == binders ty do
    throw (IO.userError s!"helper signature differs for {id}: {x.type} vs {ty}")
  IO.println s!"{id} matches the official private signature"

def main (args : List String) : IO Unit := do
  let out :: original :: args := args | throw (IO.userError "expected output and reference")
  if args.isEmpty then throw (IO.userError "expected declaration names")
  let left ← readInterface out
  let right ← readInterface original
  if args == ["--facade"] || args == ["--private-only"] then
    unless left.imports == right.imports && !right.imports.isEmpty do
      throw (IO.userError "expected matching nonempty public import lists")
    let actual ← full out
    let expected ← full original
    unless actual.imports == expected.imports do
      throw (IO.userError "private imports differ")
    unless left.constants.isEmpty && right.constants.isEmpty do
      throw (IO.userError "unexpected public declarations")
    if args == ["--private-only"] then
      let a := { left with constants := indexConstants actual }
      let b := { right with constants := indexConstants expected }
      if b.constants.isEmpty then throw (IO.userError "empty private interface")
      for (id, _) in a.constants.toList do discard <| signature b id
      for (id, _) in b.constants.toList do compareSignature a b id
      return
    unless actual.constants.isEmpty && expected.constants.isEmpty do
      throw (IO.userError "unexpected declarations in import module")
    IO.println s!"{original} matches both import lists and has no declarations"
    return
  -- Derive the manifest from the reference and reject extra exports too.
  let args ← if args.contains "--all" then do
    let names := right.constants.toList.map Prod.fst
    if names.isEmpty then throw (IO.userError "empty reference interface")
    for (id, _) in left.constants.toList do
      discard <| signature right id
    for id in names do
      unless id.toString.toName == id do
        throw (IO.userError s!"cannot represent {id} as a command-line name")
    -- The public signature of a hidden partial definition is unsafe.
    -- Check the original safety classification in the full region too.
    if names.any (fun id => id.toString.endsWith "._unsafe_rec") then
      let actual := indexConstants (← full out)
      let expected := indexConstants (← full original)
      for id in names do
        if id.toString.endsWith "._unsafe_rec" then
          let some x := actual.find? id | throw (IO.userError s!"missing private {id}")
          let some y := expected.find? id | throw (IO.userError s!"missing reference {id}")
          unless x.isPartial == y.isPartial && x.isUnsafe == y.isUnsafe do
            throw (IO.userError s!"runtime safety differs for {id}")
    let names := names.map toString
    let equations := names.filter (·.endsWith ".eq_1")
    if args.contains "--equations" && equations.isEmpty then
      throw (IO.userError "expected at least one simple equation")
    pure (args.flatMap fun arg => match arg with
      | "--all" => names
      | "--equations" => equations
      | _ => [arg])
  else pure args
  let args ← match args with
    | "--convert" :: mod :: rest => do
      let names := rest.takeWhile (fun s => !s.startsWith "--")
      if names.isEmpty then throw (IO.userError "expected signatures for conversion")
      initSearchPath (← findSysroot)
      unless (← findOLean mod.toName) == (original : System.FilePath) do
        throw (IO.userError s!"unexpected reference module for {mod}")
      -- Only use shared dependencies. Neither side may resolve a local
      -- declaration to its counterpart in the other module.
      let env ← importModules left.imports {}
      for name in names do compareSignature left right name.toName false (some env)
      let "--signatures" :: tail := rest.drop names.length
        | throw (IO.userError "expected --signatures after --convert")
      pure tail
    | ["--helper", mod, "--bodies", name] => do
      compareHelper left right mod name
      pure ["--bodies", name]
    | "--helper" :: _ => throw (IO.userError "expected a module and one public definition")
    | _ => pure args
  let localFamily := args.head? == some "--defeq-family"
  let mut specialize : Expr → Expr := id
  let args ← match args with
    | mode :: mod :: rest => do
      if !["--defeq", "--defeq-family", "--cases", "--option-callback"].contains mode then pure args else
        let (family, rest) ← if mode == "--cases" || localFamily then do
          let id :: tail := rest | throw (IO.userError "expected an inductive name")
          pure (some id.toName, tail)
        else pure (none, rest)
        let names := rest.takeWhile (fun s => !s.startsWith "--")
        if names.isEmpty then throw (IO.userError "expected declaration names")
        for name in names do compareSignature left right name.toName localFamily
        if localFamily then
          let env ← compareDefEq out original mod names (family := family)
          specialize := specializeNatAdd env
        else discard <| compareDefEq out original mod names family (mode == "--option-callback")
        match rest.drop names.length with
        | "--signatures" :: tail => pure tail
        | tail => pure tail
    | _ => pure args
  if args.isEmpty then return
  let signatures := args.takeWhile (· != "--bodies")
  let bodies := args.drop (signatures.length + 1)
  if (signatures ++ bodies).isEmpty || (args.contains "--bodies" && bodies.isEmpty) then
    throw (IO.userError "expected declaration names")
  let strict := signatures.takeWhile (· != "--levels")
  let normalized := signatures.drop (strict.length + 1)
  if signatures.contains "--levels" && normalized.isEmpty then
    throw (IO.userError "expected signatures after --levels")
  for name in strict ++ bodies do compareSignature left right name.toName localFamily (specialize := specialize)
  for name in normalized do compareSignature left right name.toName true
  unless bodies.isEmpty do
    let x := indexConstants (← full out)
    let y := indexConstants (← full original)
    for name in bodies do
      -- Use the same universe renaming as for the public signature.
      let some c := x.find? name.toName | throw (IO.userError s!"missing {name}")
      let some d := y.find? name.toName | throw (IO.userError s!"missing reference {name}")
      if name.endsWith ".ctorIdx._impl" then
        unless c.isUnsafe && d.isUnsafe && !c.isPartial && !d.isPartial do
          throw (IO.userError s!"expected unsafe tag implementation {name}")
      let some lhs := c.value? (allowOpaque := true) | throw (IO.userError s!"missing body of {name}")
      let some rhs := d.value? (allowOpaque := true) | throw (IO.userError s!"missing reference body of {name}")
      let body := rhs.instantiateLevelParams d.levelParams (c.levelParams.map mkLevelParam)
      unless lhs == body do
        throw (IO.userError s!"body differs for {name}")
      IO.println s!"{name} matches the official definition body"
