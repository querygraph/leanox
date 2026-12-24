module

public def words (n : Nat) : String :=
  let a : UInt8 := n.toUInt8 * 200
  let b : UInt64 := n.toUInt64 * 0x9e3779b97f4a7c15
  let c : UInt32 := (n.toUInt32 <<< 30) ^^^ 12345
  let d : USize := n.toUSize - 5
  s!"{a} {b} {c} {b >>> 60} {a.toNat + 1} {hash n} {hash (n, "x")} {b.toUInt8} {d % 1000} {mixHash 3 b}"

/-- A natural divisor can exceed the width of the dividend. Narrowing
it first would change the remainder. Powers wrap at the machine width. -/
public def crossWidths (n : Nat) : String :=
  let a := 2^64 - 1 - n
  let rems := [n, 2^8 + n, 2^32 + n, 2^64 + n].map fun k =>
    (a.toUInt8 % k, a.toUInt16 % k, a.toUInt32 % k, a.toUInt64 % k, a.toUSize % k)
  let powers := ((3 : USize) ^ n, ((-3 : ISize) ^ n).toInt)
  let decimal := Rat.ofScientific (n * 125) (Nat.blt n 64) (n % 9)
  s!"{rems} {powers} {decimal}"

/-- Signed machine words at every width: arithmetic that reads the sign,
division and remainder by zero and at the minimum, shifts by negative and
oversized amounts, and conversions between widths, to `Int` and to `Float`. -/
public def signedWords (n : Nat) : String :=
  let i : Int := (n : Int) - 40
  let a8 := Int8.ofInt (i * 5)
  let b8 := Int8.ofInt (i - 3)
  let a16 := Int16.ofInt (i * 999)
  let b16 := Int16.ofInt (7 - i)
  let a32 := Int32.ofInt (i * 123456)
  let b32 := Int32.ofInt (i % 5 - 2)
  let a64 := Int64.ofInt (i * 1234567890123)
  let b64 := Int64.ofInt (i - 1)
  let az := ISize.ofInt (i * 77)
  let bz := ISize.ofInt (i + 2)
  let m8 := Int8.ofInt (-128 + (n : Int) % 2)
  let s8 := [a8 + b8, a8 - b8, a8 * b8, a8 / b8, a8 % b8, a8 / 0, a8 % 0, -a8, a8.abs,
             m8 / -1, m8.abs, a8 >>> b8, a8 <<< b8, a8 >>> Int8.ofInt (-1), a8 ^^^ b8, ~~~a8]
  let s16 := [a16 / b16, a16 % b16, a16 >>> b16, a16 <<< (b16 + 20), a16 * b16]
  let s32 := [a32 / b32, a32 % b32, a32 >>> b32, a32 * b32, a32 - b32]
  let s64 := [a64 / b64, a64 % b64, a64 >>> b64, a64 * b64, -a64]
  let sz := [az / bz, az % bz, az >>> bz, az * bz]
  let cmp := [decide (a8 < b8), decide (a8 ≤ b8), decide (a16 < b16), decide (a32 ≤ b32),
              decide (a64 < b64), decide (az ≤ bz), a8 == b8]
  let conv := [a8.toInt16.toInt, a16.toInt8.toInt, a32.toInt64.toInt, a64.toInt32.toInt,
               a8.toISize.toInt, az.toInt8.toInt, a64.toInt16.toInt]
  s!"{s8.map (·.toInt)} {s16.map (·.toInt)} {s32.map (·.toInt)} {s64.map (·.toInt)} " ++
  s!"{sz.map (·.toInt)} {cmp} {conv} {a8.toFloat} {a64.toFloat} {a32.toNatClampNeg}"

/-- Floats compared by their bits: single-precision arithmetic, conversions
both ways, integers past 2^53, IEEE minimum and maximum with NaN and signed
zeros, frExp, scaleB, fma, and saturating conversions to signed words. -/
public def floats (n : Nat) : String :=
  let x : Float := n.toFloat / 7 - 3
  let y : Float := 1 / (n.toFloat - 41)
  let a : Float32 := n.toFloat32 / 7 - 3
  let b : Float32 := Float32.sqrt (n.toFloat32 + 2)
  let big := 2 ^ 60 + 2 ^ 36 + n
  let nan : Float := 0 / 0
  let z : Float := -0.0 * n.toFloat
  let bits32 := [a + b, a - b, a * b, a / b, b.sqrt, -a, a.abs, (n.toFloat32),
                 Float32.ofNat big, Float32.ofInt (-(big : Int)), x.toFloat32,
                 Float32.minimum a b, Float32.maximum a b, a.scaleB (n - 30 : Int),
                 Float32.fma a b a].map (·.toBits)
  let bits64 := [Float.minimum x nan, Float.minimumNumber x nan, Float.maximum z 0,
                 Float.minimum z 0, Float.ofNat big, x.scaleB (n : Int), y,
                 Float.fma x y x, a.toFloat, (Float.ofInt (-(big : Int))),
                 -nan, Float.ofBits 0xfff0000000000001].map (·.toBits)
  let frex := (x.frExp.1.toBits, x.frExp.2)
  let ints := [x.toInt8.toInt, (x * 1000).toInt8.toInt, (x * -1000).toInt16.toInt,
               nan.toInt32.toInt, (x * 1e30).toInt64.toInt, (y * 1e9).toISize.toInt,
               a.toInt8.toInt, (a * 1e20).toInt32.toInt]
  let words := [(x * 100).toUInt8.toNat, (a * 300).toUInt16.toNat, nan.toUInt64.toNat]
  s!"{bits32} {bits64} {frex} {ints} {words} {decide (a < b)} {a == b} {a.isNaN} {(a/0).isInf}"

/-- The low bits distinguish adjacent doubles above 2^53 and tell
    which side of a Float32 midpoint a UInt64 lies on. -/
public def wordEdges (n : Nat) : String :=
  let hi := (2 ^ 63 + 2 ^ 30 + n : Nat).toUInt64
  let mid := (2 ^ 62 + 2 ^ 38 + n : Nat).toUInt64
  let wide := (2 ^ 400 + 2 ^ 64 - n : Nat)
  let words := [hi, mid - 1, mid, mid + 1, wide.toUInt64, (0xffffffffffffffff : UInt64)]
  let doubles := words.map fun w => (w.toFloat.toBits, w.toInt64.toFloat.toBits)
  let singles := words.map fun w => (w.toFloat32.toBits, w.toInt64.toFloat32.toBits)
  let divisions := [0, 1, hi, (0xffffffffffffffff : UInt64)].map fun b =>
    (hi / b, hi % b, decide (hi < b), hi >>> b, hi <<< b)
  let m := Int64.minValue + (n % 2).toInt64
  let signed := [m / (-1), m % (-1), m.abs, m >>> (-65), m <<< (-64), m / 0, m % 0]
  let wrapped := Int64.ofInt (-(wide : Int))
  s!"{doubles} {singles} {divisions} {signed.map (·.toInt)} {wrapped.toInt}"
