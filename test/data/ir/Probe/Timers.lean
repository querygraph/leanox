module
public import Std.Internal.UV.Timer

open Std.Internal.UV

-- Reset is a no-op once a one-shot timer finishes. If preemption cost
-- us the original deadline, start a new trial. Never retry a measured
-- failure after an on-time reset.
private def checkReset (ms : UInt64) : IO Bool := do
  let period := ms * 4
  for _ in [0:3] do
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
  throw (IO.userError "missed the timer reset window three times")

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
  let fresh := !(← IO.hasFinished r2.result?)
  rep.stop
  let r3 ← rep.next
  let stopped ← Timer.mk ms false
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
