module
public import Lean.CompactedRegion

private def signedValues (n : Nat) : Array Int :=
  #[-1 - n, 2^32 - 1 - n, -2^31 - n, 2^31 + n, -2^130 - n, 2^130 + n]

/-- The 16-bit size field wraps to 0, 8 and 16 before the fourth
number crosses it four times. Compare exact values without formatting
hundreds of thousands of decimal digits. -/
private def wideValues : Array Int :=
  #[524032, 524096, 524160, 2097152].map fun n =>
    let x := Int.ofNat ((1 <<< n) + 7)
    if n == 524096 then -x else x

private def describeInts (xs : Array Int) : IO String := do
  let small := signedValues 0 ++ signedValues 7
  unless xs == small ++ wideValues do throw <| IO.userError "compacted integer mismatch"
  return toString (xs.extract 0 small.size)

/- Each runtime reads a file written by the other. -/
public unsafe def writeInts (path : String) : IO String := do
  let xs := signedValues 0 ++ signedValues 7 ++ wideValues
  let _ ← Lean.CompactedRegion.save path `Probe.Ints xs #[] none
  describeInts xs

public unsafe def readInts (path : String) : IO String := do
  let (xs, _) ← Lean.CompactedRegion.read (α := Array Int) path #[]
  describeInts xs

structure Saved where
  name : Lean.Name
  nats : Array Nat
  ints : Array Int
  text : String
  bytes : ByteArray
  x : Float
  pair : List (Nat × String)
  flag : Bool

/-- CompactedRegion.save and read: a value graph written as a region
and read back, then a second part that shares objects with the first. -/
public unsafe def regionSave (n : Nat) : IO String := do
  let dir ← IO.FS.createTempDir
  let shared := s!"shared {n}"
  let v : Saved := {
    name := `Foo.bar ++ .mkNum `x n
    nats := #[n, 2^70 + n, 0]
    ints := signedValues n
    text := shared
    bytes := (ByteArray.mk #[1, 2]).push n.toUInt8
    x := n.toFloat / 4
    pair := [(n, shared), (n+1, "b")]
    flag := n % 2 == 0
  }
  let a := dir / "a.olean"
  let b := dir / "b.olean"
  let c ← Lean.CompactedRegion.save a `Probe.Saved v #[] none
  let _ ← Lean.CompactedRegion.save b `Probe.Saved (v.pair, shared) #[] (some c)
  let (w, r) ← Lean.CompactedRegion.read (α := Saved) a #[]
  let (p, _) ← Lean.CompactedRegion.read (α := List (Nat × String) × String) b #[r]
  IO.FS.removeDirAll dir
  return s!"{w.name} {w.nats} {w.ints} {w.text} {w.bytes.toList} {w.x} {w.pair} {w.flag} {p.1} {p.2}"
