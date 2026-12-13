import Lean
import LeanExport.Parse

open Lean

-- Read binder metadata from each constant independently. The standard
-- JSON exporter can share a forall expression across different binders.
partial def components (n : Name) (acc : List Json := []) : List Json :=
  match n with
  | .anonymous => acc
  | .str p s => components p (Json.str s :: acc)
  | .num p i => components p (toJson i :: acc)

partial def kinds (t : Expr) : String :=
  match t with
  | .mdata _ b => kinds b
  | .forallE _ _ b k =>
    let tail := kinds b
    match k with
    | .default => if tail.isEmpty then "" else "e" ++ tail
    | .implicit => "i" ++ tail
    | .strictImplicit => "s" ++ tail
    | .instImplicit => "c" ++ tail
  | _ => ""

partial def labels (t : Expr) : List (List Json) :=
  match t with
  | .mdata _ b => labels b
  | .forallE n _ b _ => components n :: labels b
  | _ => []

def main (args : List String) : IO Unit := do
  let mod :: files := args | throw (IO.userError "expected module")
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := mod.toName}] {}
  let emit (n : Name) (info : ConstantInfo) := do
    if !info.isUnsafe then
      IO.println (Json.arr #[toJson (components n), Json.str (kinds info.type),
        toJson (labels info.type)]).compress
  match files with
  | [] => for (n, info) in env.constants do emit n info
  | [file] =>
    let input ← IO.FS.Handle.mk file .read
    for n in (← LeanExport.parseStream (IO.FS.Stream.ofHandle input)).constOrder do
      let some info := env.find? n | throw (IO.userError s!"unknown constant {n}")
      emit n info
  | _ => throw (IO.userError "expected one export")
