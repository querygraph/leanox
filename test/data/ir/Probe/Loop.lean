module
public import Std.Internal.UV.Loop
import Std.Internal.UV.Timer
import Std.Internal.UV.Signal
import Std.Internal.UV.UDP
import Std.Internal.UV.TCP
import Std.Internal.UV.System

open Std.Internal.UV

-- This query covers the whole process. Run it in a fresh runner.
private def sample (label : String) : IO String := do
  -- Let libuv finish closing handles from the preceding operation.
  IO.sleep 5
  return s!"{label}={← Loop.alive}"

public def loopActivity (n : Nat) : IO String := do
  let mut states := #[← sample "initial"]
  let repeating ← Timer.mk 60000 true
  states := states.push (← sample "new")
  discard <| IO.wait (← repeating.next).result?
  states := states.push (← sample "idle")
  repeating.cancel
  states := states.push (← sample "canceled repeat")
  repeating.stop
  states := states.push (← sample "stopped")
  let once ← Timer.mk 60000 false
  discard once.next
  once.reset
  states := states.push (← sample "reset")
  once.cancel
  states := states.push (← sample "canceled once")
  let signal ← Signal.mk 28 true
  discard signal.next
  signal.cancel
  states := states.push (← sample "canceled signal")
  signal.stop
  states := states.push (← sample "signal stopped")
  let local4 := Std.Net.SocketAddress.v4 ⟨⟨#v[127,0,0,1]⟩,0⟩
  let udp ← UDP.Socket.new
  udp.bind local4
  states := states.push (← sample "bound")
  discard udp.waitReadable
  states := states.push (← sample "receiving")
  udp.cancelRecv
  states := states.push (← sample "canceled receive")
  discard <| IO.wait (← System.random n.toUInt64).result?
  states := states.push (← sample "random completed")
  let tcp ← TCP.Socket.new
  tcp.bind local4
  states := states.push (← sample "TCP bound")
  tcp.listen 16
  discard tcp.waitAcceptable
  tcp.cancelAccept
  states := states.push (← sample "listener")
  discard tcp.getSockName
  return String.intercalate ", " states.toList
