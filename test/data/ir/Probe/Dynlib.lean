module
public import Lean.LoadDynlib

open Lean

public def libraryQueries (n : Nat) : IO String := do
  let some path ← IO.getEnv "LEANOX_TEST_LIBRARY" | throw (IO.userError "missing test library")
  let missing ← try
    discard <| Dynlib.load (path ++ ".absent")
    pure "unexpected success"
  catch e => pure (toString e)
  let lib ← Dynlib.load path
  let absent := (lib.get? "leanox_absent").isSome
  let present := (lib.get? "leanox_present").isSome
  let second ← Dynlib.load path
  let another := (second.get? "leanox_present").isSome
  if n % 2 == 0 then Runtime.forget (some second) else loadDynlib path
  let plugin ← try
    loadPlugin path (some "leanox_absent")
    pure "unexpected success"
  catch e => pure (toString e)
  return s!"{absent} {present} {another} {missing} {plugin}"
