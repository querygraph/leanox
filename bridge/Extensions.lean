import Lean
open Lean

partial def parts (n : Name) (acc : List Json := []) : List Json :=
  match n with
  | .anonymous => acc
  | .str p s => parts p (Json.str s :: acc)
  | .num p i => parts p (toJson i :: acc)

private def discrKey : Meta.DiscrTree.Key → Json
  | .star => toJson "star"
  | .other => toJson "other"
  | .arrow => toJson "arrow"
  | .lit (.natVal v) => Json.arr #[toJson "nat", toJson (toString v)]
  | .lit (.strVal v) => Json.arr #[toJson "str", toJson v]
  | .fvar id a => Json.arr #[toJson "fvar", toJson (parts id.name), toJson a]
  | .const n a => Json.arr #[toJson "const", toJson (parts n), toJson a]
  | .proj n i a => Json.arr #[toJson "proj", toJson (parts n), toJson i, toJson a]

unsafe def main (args : List String) : IO Unit := do
  let [mod] := args | throw (IO.userError "expected module")
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{module := mod.toName}] {} (loadExts := true)
  for (a, targets) in getAliasState env do
    for n in targets do
      IO.println (Json.arr #[toJson "alias", toJson (parts a), toJson (parts n)]).compress
  for i in [:env.header.moduleNames.size] do
    for entry in Meta.simpExtension.ext.getModuleEntries env i do
      match entry with
      | .global (.thm t) =>
        let .decl origin _ inv := t.origin | continue
        let .const n _ := t.proof | continue
        let data := Json.arr #[toJson (parts origin), toJson t.priority, toJson t.post, toJson t.perm, toJson inv, Json.arr (t.keys.map discrKey)]
        IO.println (Json.arr #[toJson "simp", toJson (parts n), data]).compress
      | .global (.toUnfold n) =>
        IO.println (Json.arr #[toJson "unfold", toJson (parts n), Json.null]).compress
      | _ => pure ()
  let instances := (Meta.instanceExtension.getState env).instanceNames
  for (n, _) in env.constants do
    let emit (tag : String) (v : Json) :=
      IO.println (Json.arr #[toJson tag, toJson (parts n), v]).compress
    if let some kind := Compiler.getInlineAttribute? env n then
      let code : Nat := match kind with
        | .inline => 0 | .noinline => 1 | .macroInline => 2 | .inlineIfReduce => 3 | .alwaysInline => 4
      emit "inline" (toJson code)
    if hasMatchPatternAttribute env n then emit "match_pattern" Json.null
    if isProtected env n then emit "protected" Json.null
    if let some out := getOutParamPositions? env n then
      emit "class" (toJson (out, (getOutLevelParamPositions? env n).getD #[]))
    if isStructure env n then
      let fields := (getStructureFields env n).map fun f => parts f
      let parents := (getStructureParentInfo env n).map fun p =>
        (parts p.structName, parts p.projFn, p.subobject)
      emit "structure" (toJson (fields, parents))
    if let some e := instances.find? n then emit "instance" (toJson (e.priority, e.synthOrder))
