module
public import Std.Internal.UV.UDP

open Std.Net Std.Internal.UV.UDP

private def awaitPacket {α} (p : IO.Promise (Except IO.Error α)) : IO α := do
  let some result ← IO.wait p.result? | throw (.userError "dropped UDP promise")
  IO.ofExcept result

private def rejected {α} (op : IO α) : IO String := do
  try
    discard op
    return "accepted"
  catch e => return toString e

public def datagrams (n : Nat) : IO String := do
  let loopback : IPv4Addr := ⟨#v[127,0,0,1]⟩
  let local4 := SocketAddress.v4 ⟨loopback, 0⟩
  let server ← Socket.new
  let unopened ← rejected server.getSockName
  server.bind local4
  let dest ← server.getSockName
  let client ← Socket.new
  let missing ← rejected (client.send #["abc".toUTF8] none)
  client.connect dest
  let peer := (← client.getPeerName) == dest
  let explicit ← rejected (client.send #["abc".toUTF8] (some dest))
  let src ← client.getSockName
  server.setBroadcast true
  server.setBroadcast false
  server.setTTL 1
  server.setMulticastLoop true
  server.setMulticastTTL 0
  let ttl ← rejected (server.setTTL 256)
  let group := IPAddr.v4 ⟨#v[239,1,2,3]⟩
  let ip6 := IPAddr.v6 ⟨#v[0,0,0,0,0,0,0,1]⟩
  let mismatch ← rejected (server.setMembership group (some ip6) 1)
  let badJoin ← rejected (server.setMembership group none 2)
  let badInterface ← rejected (server.setMulticastInterface ip6)
  server.setMulticastInterface (.v4 loopback)
  server.setMembership group (some (.v4 loopback)) 1
  server.setMembership group (some (.v4 loopback)) 0
  let cancel ← server.waitReadable
  let busy ← rejected (server.recv 32)
  server.cancelRecv
  server.cancelRecv
  let held ← cancel.isResolved
  let pending ← server.recv 2
  server.cancelRecv
  let cancelled ← pending.isResolved
  let ready ← server.waitReadable
  awaitPacket (← client.send #["ab".toUTF8, "cd".toUTF8] none)
  awaitPacket ready
  let large ← rejected (do awaitPacket (← server.recv 3))
  let reply ← client.recv 128
  awaitPacket (← server.send #[s!"ok {n}".toUTF8] (some src))
  let (data, fromServer) ← awaitPacket reply
  awaitPacket (← client.send #[ByteArray.empty] none)
  let (empty, fromClient) ← awaitPacket (← server.recv 8)
  let auto ← Socket.new
  let autoRead ← auto.recv 8
  let .v4 localAddr ← auto.getSockName | throw (.userError "expected IPv4")
  auto.cancelRecv
  let autoBound := localAddr.port != 0 && !(← autoRead.isResolved)
  let addresses := fromServer == some dest && fromClient == some src
  return s!"{unopened} {missing} {peer} {explicit} {ttl} {mismatch} {badJoin} {badInterface} {busy} {held} {cancelled} {large} {data} {empty.size} {addresses} {autoBound}"

private def cancelledWait (s : Socket) : IO (Task (Option (Except IO.Error Unit))) := do
  let p ← s.waitReadable
  s.cancelRecv
  return p.result?

public def datagrams6 (n : Nat) : IO String := do
  let local6 := SocketAddress.v6 ⟨⟨#v[0,0,0,0,0,0,0,1]⟩, 0⟩
  let a ← Socket.new
  a.bind local6
  let addr ← a.getSockName
  let b ← Socket.new
  b.bind local6
  let dropped := (← IO.wait (← cancelledWait a)).isNone
  let bytes := ByteArray.mk (Array.replicate (4096 + n) n.toUInt8)
  let read ← a.recv bytes.size.toUInt64
  awaitPacket (← b.send #[bytes] (some addr))
  let (packet, src) ← awaitPacket read
  let correct := packet == bytes && src == some (← b.getSockName)
  let c ← Socket.new
  let rebind ← rejected (c.bind addr)
  return s!"{dropped} {correct} {rebind}"
