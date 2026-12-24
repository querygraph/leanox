module
public import Std.Internal.UV.Timer
import Std.Internal.UV.Loop

open Std.Internal.UV

-- Reset is a no-op once a one-shot timer finishes. If preemption cost
-- us the original deadline, double the window. Never retry a measured
-- failure after an on-time reset.
private def checkReset (ms : UInt64) : IO Bool := do
  let mut ms := ms
  for _ in [0:7] do
    let period := ms * 4
    let t ← Timer.mk period false
    let start ← IO.monoMsNow
    let p ← t.next
    IO.sleep (ms * 2).toUInt32
    t.reset
    let elapsed := (← IO.monoMsNow) - start
    let _ ← IO.wait p.result?
    if elapsed < period.toNat then
      -- A reset should take the total from 4 to 6 units. Allow for
      -- millisecond rounding without accepting an ignored reset.
      return decide ((← IO.monoMsNow) - start ≥ (ms * 5).toNat)
    ms := ms * 2
  throw (IO.userError "missed the timer reset window seven times")

/-- Timers of Lean's event loop: one-shot, repeating, stopped, cancelled
and reset, observed through the promises they resolve. -/
public def timers (n : Nat) : IO String := do
  let ms := (n % 3 + 1).toUInt64 * 10
  let once ← Timer.mk ms false
  let p ← once.next
  let r ← IO.wait p.result?
  let again ← once.next
  let sameAfter := (← IO.hasFinished again.result?)
  let rep ← Timer.mk ms true
  let r0 ← rep.next
  let _ ← IO.wait r0.result?
  let r1 ← rep.next
  let _ ← IO.wait r1.result?
  let r2 ← rep.next
  let tick ← IO.wait r2.result?
  rep.stop
  let r3 ← rep.next
  -- A short timer can tick again before the caller checks the promise.
  -- Repeating timers fire immediately, so a long period lets us observe
  -- the next pending promise even if the caller was preempted.
  let slow ← Timer.mk 600000 true
  let first ← IO.wait (← slow.next).result?
  let next ← slow.next
  let fresh := tick.isSome && first.isSome && !(← next.isResolved)
  slow.stop
  -- Like canceled below: a short timer can fire before stop under load.
  let stopped ← Timer.mk (ms * 5) false
  let s ← stopped.next
  stopped.stop
  let s2 ← stopped.next
  -- Leave time to cancel even when the interpreter is preempted.
  let canceled ← Timer.mk (ms * 5) false
  let c ← canceled.next
  canceled.cancel
  let c2 ← canceled.next
  let _ ← IO.wait c2.result?
  let reset ← checkReset ms
  IO.sleep (ms * 3).toUInt32
  -- A promise the timer dropped never fires; Lean's reference counts may
  -- resolve it to none as soon as nothing holds it, the collector later.
  let fired (t : Task (Option Unit)) : IO Bool := do
    if ← IO.hasFinished t then return (← IO.wait t).isSome else return false
  let silent := [← fired r3.result?, ← fired s.result?, ← fired s2.result?, ← fired c.result?]
  return s!"{r.isSome} {sameAfter} {fresh} {silent} {reset}"

-- Keep far-future alarms on the queue across a short wakeup. Converting
-- the timeout to a machine int, or multiplying it in one, loses deadlines.
public def timerQueue (n : Nat) : IO String := do
  let mut timers := #[]
  for ms in #[2^43, 2^62, 2^63, 2^64 - 1] ++ Array.replicate n 600000 do
    let t ← Timer.mk ms.toUInt64 false
    timers := timers.push (t, ← t.next)
  for (t,_) in timers do t.reset
  let short ← Timer.mk 2 false
  let ready ← IO.wait (← short.next).result?
  let mut pending := true
  for (t,p) in timers do
    if ← IO.hasFinished p.result? then pending := false
    t.stop
  return s!"{ready.isSome} {pending}"

-- Cancel between requests, miss several periods, and ask for another tick.
public def timerResume (n : Nat) : IO String := do
  let t ← Timer.mk (n % 3).toUInt64 true
  let waitTick : IO Bool := do
    let p ← t.next
    return (← IO.wait p.result?).isSome
  let first ← waitTick
  t.cancel
  IO.sleep 10
  let second ← waitTick
  t.reset
  let third ← waitTick
  t.stop
  return s!"{first} {second} {third}"

private def released (stop : Bool) : IO (Task (Option Unit)) := do
  let t ← Timer.mk 600000 false
  let p ← t.next
  if stop then
    let task := p.result?
    t.stop
    return task
  t.cancel
  return p.result?

public def timerDrop (n : Nat) : IO String := do
  let t ← Timer.mk 600000 false
  let p ← t.next
  t.cancel
  let retained ← p.isResolved
  let task ← released (n % 2 == 0)
  let dropped := (← IO.wait task).isNone
  p.resolve ()
  let later := (← IO.wait p.result?).isSome
  return s!"{retained} {dropped} {later}"

public def timerOwned (n : Nat) : IO String := do
  let unused ← Timer.mk 600000 false
  discard unused.next
  unused.stop
  let t ← Timer.mk (n % 5 + 5).toUInt64 false
  let p ← t.next
  let r ← IO.wait p.result?
  return s!"{r.isSome}"

public def configureLoop (n : Nat) : IO String := do
  let t ← Timer.mk 2 false
  let p ← t.next
  Loop.configure { accumulateIdleTime := n % 2 == 0, blockSigProfSignal := n % 3 == 0 }
  Loop.configure {}
  let fired ← IO.wait p.result?
  return s!"{fired.isSome} {← timerOwned n}"
