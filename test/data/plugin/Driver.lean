module
public import Lean.LoadDynlib

public def pluginProbe (n : Nat) : IO String := do
  let entry := if n == 0 then none else some "initialize_Broken"
  try
    Lean.loadPlugin "libOuter.so" entry
    return "loaded"
  catch e => return s!"caught {e}"

public def pluginTasks (n : Nat) : IO String := do
  let tasks ← (List.range n).mapM fun _ => IO.asTask (pluginProbe 0)
  for task in tasks do
    let result ← IO.ofExcept (← IO.wait task)
    unless result == "loaded" do throw (IO.userError result)
  return "all loaded"
