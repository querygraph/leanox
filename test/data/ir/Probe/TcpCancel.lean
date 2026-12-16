module
public import Std.Internal.UV.TCP
open Std.Internal.UV.TCP Std.Net

private def cancelled (s : Socket) : IO (Task (Option (Except IO.Error Bool))) := do
  let p ← s.waitReadable
  s.cancelRecv
  return p.result?

-- A cancelled operation releases its promise. A retained promise stays
-- pending, but a task alone must eventually observe none.
public def tcpCancel (n : Nat) : IO String := do
  let server ← Socket.new
  server.bind (.v4 ⟨⟨#v[127, 0, 0, 1]⟩, 0⟩)
  server.listen 16
  let held ← server.waitAcceptable
  server.cancelAccept
  server.cancelAccept
  let acceptResolved ← held.isResolved
  let client ← Socket.new
  let connected ← client.connect (← server.getSockName)
  let some (.ok conn) ← IO.wait (← server.accept).result? | throw (.userError "accept")
  let some (.ok _) ← IO.wait connected.result? | throw (.userError "connect")
  let p ← conn.recv? 32
  let busy ← try discard conn.waitReadable; pure "ok" catch e => pure (toString e)
  conn.cancelRecv
  conn.cancelRecv
  let readResolved ← p.isResolved
  let dropped := (← IO.wait (← cancelled conn)).isNone
  let reader ← conn.recv? 32
  discard <| IO.wait (← client.send #[ByteArray.mk #[n.toUInt8]]).result?
  let some (.ok (some bytes)) ← IO.wait reader.result? | throw (.userError "recv")
  return s!"{acceptResolved} {busy} {readResolved} {dropped} {bytes.data}"
