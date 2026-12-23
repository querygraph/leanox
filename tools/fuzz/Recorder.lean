import Lean

/-! What a random generator asks Lean's kernel, kept so that another
kernel can be asked the same. `tools/kernel_fuzz.py` puts these
functions in the place of the kernel's own in a generator's source.
Each gives the kernel's answer and records the question. `finish` then
adds every question to the file as a declaration, checked or not, and
prints stock Lean's verdict on it.

A question about terms becomes a theorem by reflexivity: `a = b`, or
`a = r` for the `r` it reduces to. -/
open Lean

namespace Recorder

structure Question where
  env : Environment
  decl : Declaration

initialize asked : IO.Ref (Array Question) ← IO.mkRef #[]

private unsafe def recordImpl {α : Type} (qs : List Question) (a : α) : α :=
  match unsafeBaseIO (do asked.modify (· ++ qs.toArray); return a) with
  | r => r

@[implemented_by recordImpl]
private def record {α : Type} (_ : List Question) (a : α) : α := a

/-- `a = b` by reflexivity for all values of the variables in scope,
when both terms have a type and no metavariables. -/
private def equation (env : Environment) (lctx : LocalContext) (a b : Expr) : List Question :=
  if [a, b].any (fun e => e.hasMVar || e.hasLooseBVars) then [] else
  let sort := do Kernel.whnf env lctx (← Kernel.check env lctx (← Kernel.check env lctx a))
  match Kernel.check env lctx a, sort with
  | .ok type, .ok (.sort u) =>
    let params := (collectLevelParams {} a |> (collectLevelParams · b) |> (collectLevelParams · type)).params
    [{ env, decl := .thmDecl {
        name := `equation, levelParams := params.toList
        type := lctx.mkForall lctx.getFVars (mkApp3 (mkConst ``Eq [u]) type a b)
        value := lctx.mkLambda lctx.getFVars (mkApp2 (mkConst ``Eq.refl [u]) type a) } }]
  | _, _ => []

def _root_.Lean.Environment.askDecl (env : Environment) (heartbeats depth : USize) (d : Declaration)
    (token : Option IO.CancelToken) : Except Kernel.Exception Environment :=
  record [{ env, decl := d }] (env.addDeclCore heartbeats depth d token)

/-- An environment made from nothing has no file to go with: not kept. -/
def _root_.Lean.Kernel.Environment.askDecl (env : Kernel.Environment) (heartbeats depth : USize)
    (d : Declaration) (token : Option IO.CancelToken) : Except Kernel.Exception Kernel.Environment :=
  env.addDeclCore heartbeats depth d token

def isDefEq (env : Environment) (lctx : LocalContext) (a b : Expr) : Except Kernel.Exception Bool :=
  record (equation env lctx a b) (Kernel.isDefEq env lctx a b)

def whnf (env : Environment) (lctx : LocalContext) (a : Expr) : Except Kernel.Exception Expr :=
  match Kernel.whnf env lctx a with
  | .ok r =>
    -- A computed number must also not be equal to the next one.
    let wrong := match r with
      | .lit (.natVal n) => equation env lctx a (mkRawNatLit (n + 1))
      | _ => []
    record (equation env lctx a r ++ wrong) (.ok r)
  | r => r

/-! A generator uses one name in every case. Each declaration gets its
own, and a later one that mentions it is made to follow, unless the
name already meant something in the file. -/
abbrev Renames := NameMap Name

private def rename (names : Renames) (n : Name) : Name :=
  let rec go : Name → Option Name
    | .anonymous => none
    | m@(.str p s) => names.find? m <|> (go p).map (.str · s)
    | m@(.num p i) => names.find? m <|> (go p).map (.num · i)
  (if n.isAnonymous then names.find? n else go n).getD n

private partial def renameExpr (names : Renames) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => some (.const (rename names n) us)
    | .proj s i x => some (.proj (rename names s) i (renameExpr names x))
    | _ => none

private def renameDecl (names : Renames) (d : Declaration) : Declaration :=
  let name := rename names
  let expr := renameExpr names
  let const (v : ConstantVal) := { v with name := name v.name, type := expr v.type }
  let defn (v : DefinitionVal) :=
    { v with toConstantVal := const v.toConstantVal, value := expr v.value, all := v.all.map name }
  match d with
  | .axiomDecl v => .axiomDecl { v with toConstantVal := const v.toConstantVal }
  -- A stored partial definition is one Lean added as a block of one,
  -- which it lets mention other partial definitions.
  | .defnDecl v => if v.safety == .partial then .mutualDefnDecl [defn v] else .defnDecl (defn v)
  | .thmDecl v => .thmDecl { v with toConstantVal := const v.toConstantVal, value := expr v.value, all := v.all.map name }
  | .opaqueDecl v => .opaqueDecl { v with toConstantVal := const v.toConstantVal, value := expr v.value, all := v.all.map name }
  | .mutualDefnDecl vs => .mutualDefnDecl (vs.map fun v => { defn v with all := vs.map (name ·.name) })
  | .inductDecl us np types uns => .inductDecl us np (types.map fun t =>
      { name := name t.name, type := expr t.type,
        ctors := t.ctors.map fun c => { name := name c.name, type := expr c.type } }) uns
  | .quotDecl => .quotDecl

private def declared : Declaration → List Name
  | .inductDecl _ _ types _ => types.flatMap fun t => t.name :: t.ctors.map (·.name)
  | d => d.getNames

/-- Whether a term is closed and `known` holds of every constant it
mentions, a projection's structure among them. -/
private def storable (known : Name → Bool) (e : Expr) : Bool :=
  !e.hasLooseBVars && !e.hasFVar && !e.hasMVar && !e.hasLevelMVar && (e.find? fun
    | .const n _ | .proj n _ _ => !known n
    | _ => false).isNone

private def distinctNames (d : Declaration) : Bool :=
  let distinct (us : List Name) := us.eraseDups.length == us.length
  distinct (declared d) && match d with
  | .inductDecl us _ _ _ => distinct us
  | .axiomDecl v => distinct v.levelParams
  | .defnDecl v => distinct v.levelParams
  | .thmDecl v => distinct v.levelParams
  | .opaqueDecl v => distinct v.levelParams
  | .mutualDefnDecl vs => vs.all (distinct ·.levelParams)
  | .quotDecl => true

private def expressions : Declaration → List Expr
  | .inductDecl _ _ types _ => types.flatMap fun (t : InductiveType) => t.type :: t.ctors.map (·.type)
  | .axiomDecl v => [v.type]
  | .defnDecl v => [v.type, v.value]
  | .thmDecl v => [v.type, v.value]
  | .opaqueDecl v => [v.type, v.value]
  | .mutualDefnDecl vs => vs.flatMap fun (v : DefinitionVal) => [v.type, v.value]
  | .quotDecl => []

/-- Whether a declaration may mention itself, as a file is ordered: an
inductive type, or definitions of one kind that are not safe. -/
private def mayRecur : Declaration → Bool
  | .inductDecl .. => true
  | .defnDecl v => v.safety != .safe
  | .mutualDefnDecl vs => vs.all fun v =>
      v.safety != .safe && some v.safety == vs.head?.map (·.safety)
        && some v.levelParams == vs.head?.map (·.levelParams)
  | _ => false

/-- The definitions and theorems of this file that Lean refuses, and all
that mention them: a generator written for another version may build on
some, and what follows from an ill-typed definition is no question. -/
private def unsoundHere (env : Environment) : NameSet := Id.run do
  let here := env.constants.map₂.toList
  let mut bad : NameSet := {}
  for (n, c) in here do
    let again := match c with
      | .defnInfo v => some (Declaration.defnDecl { v with name := `Again ++ n })
      | .thmInfo v => some (.thmDecl { v with name := `Again ++ n })
      | _ => none
    if let some d := again then
      if let .error _ := env.addDeclCore 200000000 10000 d none then bad := bad.insert n
  let mut size := 0
  while bad.size != size do
    size := bad.size
    for (n, c) in here do
      if !([c.type] ++ (c.value? (allowOpaque := true)).toList).all (storable (!bad.contains ·)) then
        bad := bad.insert n
  return bad

/-- An `.olean` file holds definitions, not blocks. Members that disagree
on safety or universe parameters are no block to LeanOx, which checks
each by itself, so there is no question to compare. -/
def agrees : Declaration → Bool
  | .mutualDefnDecl (d :: ds) => ds.all fun e => e.safety == d.safety && e.levelParams == d.levelParams
  | _ => true

/-- Add what was asked and print a line for each: the verdict and the
names declared. A question is `skipped` when Lean gives up on it or
will not store it at all, when it rests on a definition Lean refuses, or
when LeanOx would refuse to load the file at all: a term that is open or
mentions a constant that does not exist, a name declared twice, a
definition by itself. A block whose members disagree is `separate`. -/
def finish : CoreM Unit := do
  let mut names : Renames := {}
  let mut i := 0
  let file ← getEnv
  let bad := unsoundHere file
  for q in ← asked.get do
    i := i + 1
    let own := declared q.decl
    let mut renamed := names
    for n in own do renamed := renamed.insert n (.num `Fuzz i ++ n)
    let d := renameDecl renamed q.decl
    let env ← getEnv
    let verdict := match env.addDeclCore 200000000 10000 d none with
      | .ok _ => "accept"
      | .error .deterministicTimeout | .error .deepRecursion
      | .error .excessiveMemory | .error .interrupted => "skipped"
      | .error _ => "reject"
    if verdict == "skipped" then IO.println "RECORDED skipped limit"; continue
    let known n := env.contains n || (mayRecur d && (declared d).contains n)
    unless distinctNames d && (expressions d).all (storable known) do IO.println "RECORDED skipped unloadable"; continue
    unless agrees d do IO.println "RECORDED skipped separate"; continue
    unless (expressions d).all (storable (!bad.contains ·)) do IO.println "RECORDED skipped unsound"; continue
    match env.addDeclCore 0 0 d none (doCheck := false) with
    | .ok env =>
      setEnv env
      if verdict == "accept" then
        for n in own do unless file.contains n do names := names.insert n (rename renamed n)
      IO.println s!"RECORDED {verdict} {" ".intercalate (declared d |>.map toString)}"
    | .error _ => IO.println "RECORDED skipped refused"

end Recorder
