import Lean.Replay
import Lean.Compiler.IR.Checker
import Lean.Util.ForEachExpr

open Lean

-- Recompute the packed fields with Lean's constructors. Kernel replay
-- alone can miss damaged caches when it never compares two expressions.
private def checkName (n : Name) : IO Unit := do
  let copy ← match n with
    | .anonymous => pure Name.anonymous
    | .str p s => do checkName p; pure (Name.mkStr p s)
    | .num p i => do checkName p; pure (Name.mkNum p i)
  unless n.hash == copy.hash do throw (IO.userError s!"bad name hash for {n}")

private def checkLevel (u : Level) : IO Unit := do
  let copy ← match u with
    | .zero => pure Level.zero
    | .param n => do checkName n; pure (mkLevelParam n)
    | .succ x => do checkLevel x; pure (mkLevelSucc x)
    | .max x y => do checkLevel x; checkLevel y; pure (mkLevelMax x y)
    | .imax x y => do checkLevel x; checkLevel y; pure (mkLevelIMax x y)
    | .mvar _ => throw (IO.userError "unresolved universe")
  unless u.data == copy.data do throw (IO.userError s!"bad level data for {u}")

private def checkTerm (term : Expr) : IO Unit := term.forEach fun e => do
  let copy ← match e with
    | .bvar i => pure (mkBVar i)
    | .sort u => do checkLevel u; pure (mkSort u)
    | .const n us => do checkName n; us.forM checkLevel; pure (mkConst n us)
    | .app f a => pure (mkApp f a)
    | .lam n t b k => do checkName n; pure (mkLambda n k t b)
    | .forallE n t b k => do checkName n; pure (mkForall n k t b)
    | .letE n t v b k => do checkName n; pure (mkLet n t v b k)
    | .lit l => pure (mkLit l)
    | .proj n i x => do checkName n; pure (mkProj n i x)
    | _ => throw (IO.userError "unexpected expression")
  unless (e.data : UInt64) == (copy.data : UInt64) do
    throw (IO.userError s!"bad expression data for {e}, stored {repr e.data}, expected {repr copy.data}")

-- Based on LeanChecker.replayFromImports. Recheck each module against
-- just its own imports, then exercise the ordinary root import path.
unsafe def main (args : List String) : IO Unit := do
  -- Load this verifier from the toolchain before selecting the staged
  -- package. A rebuilt Lean module must not shadow the verifier itself.
  let (paths, args) := match args with
    | "--staged" :: dir :: rest => ([System.FilePath.mk dir], rest)
    | _ => ([], args)
  initSearchPath (← findSysroot) paths
  for arg in args do
    let file ← findOLean arg.toName
    let (iface, region) ← readModuleData file
    let parts ← if iface.isModule then
        readModuleDataParts #[file, file.addExtension "server", file.addExtension "private"]
      else pure #[(iface, region)]
    let some (mod, _) := parts.back? | throw (IO.userError s!"missing module {arg}")
    if iface.isModule then
      let full := mod.constants.foldl (fun m c => m.insert c.name c) ({} : NameMap ConstantInfo)
      for (view, _) in parts.extract 0 2 do
        unless view.isModule && view.imports == mod.imports do
          throw (IO.userError s!"inconsistent module header for {arg}")
        for c in view.constants do
          let some d := full.find? c.name | throw (IO.userError s!"missing definition {c.name}")
          unless c.toConstantVal == d.toConstantVal do
            throw (IO.userError s!"inconsistent signature for {c.name}")
          if let some v := c.value? true then
            unless d.value? true == some v do
              throw (IO.userError s!"inconsistent exposed body for {c.name}")
    -- Lean 4.36 caches package names in findOLean. Those names can point
    -- into imported regions, so keep the regions mapped for this process
    -- through the final root import.
    let env ← importModules mod.imports {} (loadExts := false)
    do
      let mut added := {}
      for n in mod.constNames, info in mod.constants do
        checkName n
        info.levelParams.forM checkName
        checkTerm info.type
        if let some v := info.value? true then checkTerm v
        if let .recInfo r := info then
          for rule in r.rules do checkTerm rule.rhs
        added := added.insert n info
      discard <| env.toKernelEnv.replay added
      for (n, entries) in mod.entries do
        if n == `Lean.IR.declMapExt then
          let decls : Array IR.Decl := unsafeCast entries
          let ctx : Core.Context := {fileName := file.toString, fileMap := default}
          discard <| (IR.checkDecls decls).toIO ctx {env}
          IO.println s!"Lean checked {decls.size} IR functions for {arg}"
      IO.println s!"Lean replayed {arg} ({mod.constants.size} declarations)"
    -- Import resolution may retain names from the module until process exit.
    let _ := region
  if let some entry := args.getLast? then
    withImportModules #[{ module := entry.toName }] {} fun _ => pure ()
