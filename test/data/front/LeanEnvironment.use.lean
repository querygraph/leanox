import Lean.Data.Json
import Lean.Environment

open Lean

def readKey (s : String) : Except String Name := do
  let obj ← Json.parse s
  let stem ← (← obj.getObjVal? "prefix").getStr?
  let i ← (← obj.getObjVal? "index").getNat?
  return .num (.mkSimple stem) i

#eval show IO Unit from do
  let data := Json.mkObj [("index", toJson (17 : Nat)), ("prefix", toJson "δοκιμή")]
  let .ok key := readKey data.compress | throw (IO.userError "JSON round trip")
  unless key == Name.num (.mkSimple "δοκιμή") 17 do throw (IO.userError "wrong name")
  let before := (PersistentHashMap.empty : PersistentHashMap Name Nat).insert key 1
  let after := before.insert key 2
  unless before.find? key == some 1 && after.find? key == some 2 do
    throw (IO.userError "persistent update")
  let k := (← mkEmptyEnvironment).toKernelEnv
  let d := Declaration.axiomDecl {
    name := key, type := .sort 0, levelParams := [], isUnsafe := false }
  let .ok ext := k.addDeclCore 0 0 d none | throw (IO.userError "cannot add axiom")
  unless (k.find? key).isNone && (ext.find? key).isSome do
    throw (IO.userError "environment visibility")
  let .error (.alreadyDeclared _ name) := ext.addDeclCore 0 0 d none
    | throw (IO.userError "missing duplicate error")
  IO.println s!"{name} {before.find? name} {after.find? name}"
