module
public import Lean.Util.Profile
open Lean

public def runProfile (_ : List String) : IO UInt32 := do
  let enabled := profiler.set {} true
  let opts := profiler.threshold.set enabled 0
  displayCumulativeProfilingTimes
  let saved ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let start ← IO.monoNanosNow
  IO.withStderr (IO.FS.Stream.ofBuffer saved) do
    profileitIO "outer" opts (decl := Name.num (.str `Foo "") 4) do
      profileitIO "child" opts (IO.sleep 30)
      profileitIO "child" opts (IO.sleep 10)
    IO.println ((← IO.monoNanosNow) - start)
    let quiet := profiler.threshold.set enabled 1000000
    -- On a single worker the parent must suspend while its children run.
    let parent ← IO.asTask do
      profileitIO "waiting" quiet do
        let tasks ← (List.range 8).mapM fun _ => IO.asTask do
          profileitIO "suppressed" quiet (IO.sleep 2)
        for task in tasks do
          IO.ofExcept (← IO.wait task)
    IO.ofExcept (← IO.wait parent)
    profileitIO "off" {} (IO.sleep 1)
    displayCumulativeProfilingTimes
  IO.println s!"redirected: {(String.fromUTF8? (← saved.get).data).get!}"
  profileitIO "final" opts (IO.sleep 3)
  displayCumulativeProfilingTimes
  return 0
public def main := runProfile
