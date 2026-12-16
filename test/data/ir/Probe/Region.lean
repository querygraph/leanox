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

/- Values stored in polymorphic containers have Lean's boxed layout.
   Include both small and high-bit-set words, and check floating bits. -/
private abbrev Payload := Array Int × List UInt64 × List USize × List Float × List Float32

private def describePayload (p : Payload) : IO String := do
  let (xs, words, sizes, doubles, singles) := p
  return s!"{← describeInts xs} {words} {sizes} {doubles.map Float.toBits} {singles.map Float32.toBits}"

/- Each runtime reads a file written by the other. -/
public unsafe def writeInts (path : String) : IO String := do
  let xs := signedValues 0 ++ signedValues 7 ++ wideValues
  let p : Payload := (xs, [0, 7, 2^64 - 1], [1, 2^63], [-0.0, 1.5], [0.25, -3.5])
  let _ ← Lean.CompactedRegion.save path `Probe.Ints p #[] none
  describePayload p

public unsafe def readInts (path : String) : IO String := do
  let (p, _) ← Lean.CompactedRegion.read (α := Payload) path #[]
  describePayload p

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
  -- Another importer can release its mapping while ours is live.
  let (_, other) ← Lean.CompactedRegion.read (α := Saved) a #[]
  other.free
  let (p, _) ← Lean.CompactedRegion.read (α := List (Nat × String) × String) b #[r]
  IO.FS.removeDirAll dir
  return s!"{w.name} {w.nats} {w.ints} {w.text} {w.bytes.toList} {w.x} {w.pair} {w.flag} {p.1} {p.2}"

/-- Separate files can request the same mapping address. Saving their
    roots together must preserve both objects. -/
public unsafe def regionIdentity (n : Nat) : IO String := do
  let dir ← IO.FS.createTempDir
  let a := dir / "a.olean"
  let b := dir / "b.olean"
  let out := dir / "out.olean"
  let _ ← Lean.CompactedRegion.save a `Probe.Same (n, n+1) #[] none
  let _ ← Lean.CompactedRegion.save b `Probe.Same (n, n+2) #[] none
  let (x, _) ← Lean.CompactedRegion.read (α := Nat × Nat) a #[]
  let (y, _) ← Lean.CompactedRegion.read (α := Nat × Nat) b #[]
  let _ ← Lean.CompactedRegion.save out `Probe.Both (x, y) #[] none
  let (z, _) ← Lean.CompactedRegion.read (α := (Nat × Nat) × (Nat × Nat)) out #[]
  IO.FS.removeDirAll dir
  return s!"{z.1} {z.2}"
