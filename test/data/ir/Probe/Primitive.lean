module

/- Keep a call through a function value beside each direct extern call.
   The interpreter must agree with Lean on both routes. -/
@[noinline, nospecialize] private def indirect {α β : Type} (f : α → β) (a : α) := f a

public def primitiveCalls (n : Nat) : String :=
  let edges : List Int := [0, 2^31, 2^62, 2^64, 2^256]
  let delta := (n : Int) - 1
  let rows := edges.flatMap fun k => [k + delta, -k - delta]
  let arithmetic := rows.map fun a =>
    let b := 1 - a
    let direct := (Int.neg a, Int.add a b, Int.sub a b, a == b, decide (a < b), decide (a ≤ b))
    let via := (indirect Int.neg a, indirect Int.add a b, indirect Int.sub a b,
                indirect (· == ·) a b, indirect (fun x y => decide (x < y)) a b,
                indirect (fun x y => decide (x ≤ y)) a b)
    (direct, direct == via)
  let xs := #[n, n + 1, n + 2]
  let i := n % xs.size
  let ys := indirect (Array.set! (α := Nat)) xs i (n + 3)
  let text := s!"λ{n}🐫"
  let bytes := text.toUTF8
  let pos := n % bytes.size
  let changed := bytes.set! pos 65
  let via := indirect ByteArray.set! bytes pos 65
  let same := changed == via && bytes.get! pos == indirect ByteArray.get! bytes pos &&
    text.utf8ByteSize == indirect String.utf8ByteSize text &&
    text.length == indirect String.length text
  s!"{arithmetic} {ys} {xs.set! i (n + 3) == ys} {xs} {same} {bytes.data} {changed.data}"

/- A heap address is process-local. Compare its tag and alignment, and
   the entire address for an immediate. -/
private unsafe def observe {α : Type} (x : α) :=
  let p := ptrAddrUnsafe x
  (isScalarObj x, getObjTagNat x, if p % 2 == 0 then 0 else p)

public unsafe def integerObjects (n : Nat) : String :=
  let x := -(n : Int) - 1
  let y := x + 2^32
  let ints := [x, y, -2^31 - n, 2^31 - 1 + n, -2^100 - n, 2^100 + n]
  let nats := [n, 2^32 - 1 - n, 2^62 + n, 2^63 - 1 + n]
  s!"{ints.map observe} {nats.map observe} {ptrAddrUnsafe x != ptrAddrUnsafe y}"

public def buildBytes (n : Nat) : String := Id.run do
  let mut b := ByteArray.empty
  for i in [:n] do
    b := b.push i.toUInt8
  let left := b.push 17
  let right := indirect ByteArray.push b 42
  return s!"{b.size} {hash b} {left.get! n} {right.get! n} {hash left} {hash right} {b == ByteArray.mk b.data}"
