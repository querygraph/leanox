module
public import Std.Internal.UV.System
public import Std.Net.Addr
open Std.Internal.UV.System

private def ticks (t : CPUTimes) := #[t.user, t.nice, t.sys, t.idle, t.irq]

-- Frequencies can change between samples on Linux. On macOS libuv
-- reports a fixed frequency, so compare the exact value there.
private def identityOf (c : CPUInfo) :=
  (c.model, if System.Platform.isOSX then c.speed else 0)

public def hardwareQueries (_ : Nat) : IO String := do
  let before ← cpuInfo
  let total ← totalMemory
  let limit ← constrainedMemory
  let free ← freeMemory
  let available ← availableMemory
  let after ← cpuInfo
  let monotone := (before.zip after).all fun (a,b) =>
    ((ticks a.times).zip (ticks b.times)).all fun (x,y) => x <= y
  let active := after.any fun c => (ticks c.times).any (· != 0)
  let valid := free > 0 && free <= total && available > 0 && available <= total
  return s!"{before.size} {after.size} {hash (after.map identityOf)} {monotone} {active} {total} {limit} {valid}"

-- Compare the complete ordered records without printing local addresses.
public def interfaceQueries (_ : Nat) : IO String := do
  let rows ← Std.Net.interfaceAddresses
  let fields := rows.map fun row =>
    (row.name, row.physicalAddress.octets.toArray, row.isLoopback,
     toString row.address, toString row.netMask)
  return s!"{rows.size} {hash fields}"

-- Compare IO.Error details as well as the result. An interpreter can
-- run without the writable argv space that a native main provides.
public def titleQueries (n : Nat) : IO String := do
  let title := if n == 0 then "bad\x00title" else s!"lean-λ-{n}"
  let before ← try getProcessTitle catch e => pure (toString e)
  let status ← try setProcessTitle title; pure "ok" catch e => pure (toString e)
  let after ← try getProcessTitle catch e => pure (toString e)
  return reprStr (before, status, after)
