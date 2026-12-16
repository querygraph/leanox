module
public import Std.Internal.UV.DNS
public import Std.Internal.UV.System

open Std.Net Std.Internal.UV

private def outcome {α} (showValue : α → String)
    (op : IO (IO.Promise (Except IO.Error α))) : IO String := do
  try
    match ← IO.wait (← op).result? with
    | some (.ok v) => return showValue v
    | some (.error e) => return s!"async {e}"
    | none => throw (.userError "promise dropped")
  catch e => return s!"sync {e}"

-- Submit more operations than the resolver pool can run at once.
-- Keep every address in resolver order, including protocol duplicates.
public def blockingQueries (n : Nat) : IO String := do
  let mut pending := #[]
  for i in [0:12] do
    let family := ((n + i) % 3).toUInt8
    pending := pending.push (← DNS.getAddrInfo "127.0.0.1" "80" family)
  let bytes ← System.random n.toUInt64
  let mut results := #[]
  for p in pending do
    results := results.push (← outcome toString (pure p))
  for (host, service, family) in [("::1", "http", 2), ("::1", "", 1),
      ("127.0.0.1", "invalid-service-name", 0), ("", "80", 0), ("", "", 0)] do
    results := results.push (← outcome toString (DNS.getAddrInfo host service family))
  let local4 := SocketAddress.v4 ⟨⟨#v[127,0,0,1]⟩, 80⟩
  let local6 := SocketAddress.v6 ⟨⟨#v[0,0,0,0,0,0,0,1]⟩, 0⟩
  for addr in [local4, local6] do
    results := results.push (← outcome toString (DNS.getNameInfo addr))
  let size := fun (a : ByteArray) => toString a.size
  results := results.push (← outcome size (pure bytes))
  for len in [2147483648, 18446744073709551615] do
    results := results.push (← outcome size (System.random len))
  return toString results
