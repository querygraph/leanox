module
public import Std.Internal.UV.Signal

open Std.Internal.UV

-- Lean assigns SIGWINCH number 28 on Darwin and Linux. The child targets
-- only this process. Every round has a promise that fences delivery.
private def fire : IO Unit := do
  discard <| IO.Process.run {cmd := "/bin/kill", args := #["-WINCH", toString (← IO.Process.getPID)]}

public def signals (n : Nat) : IO String := do
  let once ← Signal.mk 28 false
  let repeatSig ← Signal.mk 28 true
  once.stop
  let canceled ← Signal.mk 28 false
  let abandoned ← canceled.next
  canceled.cancel
  let first ← once.next
  let old ← repeatSig.next
  let aliasPromise ← repeatSig.next
  repeatSig.cancel
  fire
  let a ← IO.wait first.result?
  let b ← IO.wait (← once.next).result?
  let resumed ← IO.wait (← canceled.next).result?
  let c ← IO.wait (← repeatSig.next).result?
  let pending ← repeatSig.next
  let aliasNext ← repeatSig.next
  let status := (← abandoned.isResolved, ← old.isResolved, ← aliasPromise.isResolved, ← pending.isResolved)
  fire
  let d ← IO.wait pending.result?
  let e ← IO.wait aliasNext.result?
  let supplied ← repeatSig.next
  supplied.resolve (Int.ofNat n)
  fire
  let f ← IO.wait (← repeatSig.next).result?
  repeatSig.stop
  let stopped ← (← repeatSig.next).isResolved
  let bad ← Signal.mk (if n % 2 == 0 then 0 else -1) false
  let error ← try
    discard bad.next
    pure "accepted"
  catch err => pure (toString err)
  return reprStr (a, b, resumed, c, status, d, e, f, stopped, error)
