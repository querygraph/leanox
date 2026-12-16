module
public import Std.Sync.Channel
public import Std.Sync.CancellationContext

open Std

-- Queue all waiters before the event that wakes them. No timing assumptions.
private def unbounded (n : Nat) : IO String := do
  let ch ← CloseableChannel.new (α := Nat)
  let first ← ch.recv
  let last ← ch.recv
  let sent ← ch.trySend n
  let closed ← ch.close.toBaseIO
  let again ← ch.close.toBaseIO
  return s!"{sent} {← IO.wait first} {← IO.wait last} {closed.isOk} {again.isOk}"

-- Closing a full buffer fails the pending send. Its two earlier values survive.
private def bounded (n : Nat) : IO String := do
  let ch ← CloseableChannel.new (α := Nat) (some 2)
  let first ← ch.trySend n
  let second ← ch.trySend (n+1)
  let full ← ch.trySend (n+2)
  let pending ← ch.send (n+3)
  discard ch.close.toBaseIO
  let sent ← IO.wait pending
  let values ← [0, 1, 2].mapM fun _ => do IO.wait (← ch.recv)
  return s!"{first} {second} {full} {sent.isOk} {values}"

-- A waiting sender on a rendezvous channel still has a value to deliver.
private def rendezvous (n : Nat) : IO String := do
  let ch ← CloseableChannel.new (α := Nat) (some 0)
  let pending ← ch.send n
  discard ch.close.toBaseIO
  let value ← IO.wait (← ch.recv)
  let sent ← IO.wait pending
  return s!"{value} {sent.isOk} {← ch.trySend n} {← IO.wait (← ch.recv)}"

private def cancellation (n : Nat) : IO String := do
  let root ← CancellationContext.new
  let child ← root.fork
  let leaf ← child.fork
  let sibling ← root.fork
  let waiting ← leaf.done
  let before ← root.countAliveTokens
  child.cancel (.custom s!"job {n}")
  waiting.block
  let after ← root.countAliveTokens
  let cancelled ← sibling.isCancelled
  root.cancel .shutdown
  let late ← root.fork
  return s!"{before} {after} {cancelled} {← root.countAliveTokens} " ++
    s!"{← leaf.getCancellationReason} {← sibling.getCancellationReason} {← late.getCancellationReason}"

public def channels (n : Nat) : IO String := do
  return s!"{← unbounded n} | {← bounded n} | {← rendezvous n} | {← cancellation n}"
