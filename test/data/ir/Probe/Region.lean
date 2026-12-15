module
public import Lean.CompactedRegion

private def signedValues (n : Nat) : Array Int :=
  #[-1 - n, 2^32 - 1 - n, -2^31 - n, 2^31 + n, -2^130 - n, 2^130 + n]

/- Each runtime reads a file written by the other. -/
public unsafe def writeInts (path : String) : IO String := do
  let xs := signedValues 0 ++ signedValues 7
  let _ ← Lean.CompactedRegion.save path `Probe.Ints xs #[] none
  return toString xs

public unsafe def readInts (path : String) : IO String := do
  let (xs, _) ← Lean.CompactedRegion.read (α := Array Int) path #[]
  return toString xs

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
    bytes := ⟨#[1, 2, n.toUInt8]⟩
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
