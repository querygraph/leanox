module
public import Probe.Cadical
public import Lean.Data.Json
public import Std.Data.HashMap
public import Std.Data.TreeMap
public import Std.Sync.Mutex
public import Std.Net.Addr
public import Lean.Util.PtrSet
public import Lean.Util.FindExpr
public import Lean.Util.ReplaceExpr
public import Lean.MetavarContext
public import Lean.Environment
public import Lean.AddDecl
public import Lean.Meta.Constructions.CasesOn
public import Std.Internal.UV

/-! Entry points for the IR evaluator test. Each takes one natural number
and returns a string, so the same calls run under standard Lean. -/

public def sumTo (n : Nat) : String := Id.run do
  let mut s := 0
  for i in [0:n] do s := s + i
  return toString s

public def ranges (n : Nat) : String := Id.run do
  let mut s := 0
  for i in *...n do
    if i % 3 = 0 then continue
    if i > 40 then break
    s := s + i * i
  return toString s

public def digits (n : Nat) : String :=
  toString n ++ "!" ++ toString (n.toDigits 2 |>.length) ++ s!" {n * n} {(n : Int) - 1000}"

public def arrays (n : Nat) : String :=
  let a := (Array.range n).map (· * 7 % 13)
  toString (a.qsort (· < ·)) ++ toString (a.foldl (· + ·) 0) ++ toString (a.filter (· > 5)).size

public def lists (n : Nat) : String :=
  let xs := (List.range n).map fun i => (i, s!"v{i}")
  toString (xs.reverse.take 3) ++ toString (xs.lookup 2) ++ String.intercalate "," (xs.map (·.2))

public def refs (n : Nat) : IO String := do
  let r ← IO.mkRef n
  for _ in [0:n] do r.modify (· + 2)
  return toString (← r.get)

public def factorial : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * factorial k

public def big (n : Nat) : String :=
  toString (2 ^ n + 1) ++ " " ++ toString ((3 ^ n) % (2 ^ 61 - 1)) ++ " " ++
    toString (-(7 : Int) ^ n / 13) ++ " " ++ toString (Nat.gcd (factorial n) (10 ^ 9))

public def strings (n : Nat) : String :=
  let s := String.join ((List.range n).map fun i => s!"é{i}λ ")
  s!"{s.length} {s.utf8ByteSize} {s.toUpper.take 9} {s.splitOn " " |>.length} {s.contains 'λ'} {(s.drop 3).take 4} {"a,b,,c".splitOn ","} {s.trimAscii.toString.endsWith "λ"} {"hello".capitalize} {"x".isPrefixOf "xy"} {String.ofList ['a', 'β']} {"abc".toList.reverse} {decide ("zebra" < "apple")} {s.hash % 1000}"

public def chars (n : Nat) : String :=
  let c := Char.ofNat (n + 955)
  s!"{c} {c.toNat} {c.isAlpha} {'q'.toUpper} {c.toString.utf8ByteSize} {repr c} {'7'.isDigit}"

public def words (n : Nat) : String :=
  let a : UInt8 := n.toUInt8 * 200
  let b : UInt64 := n.toUInt64 * 0x9e3779b97f4a7c15
  let c : UInt32 := (n.toUInt32 <<< 30) ^^^ 12345
  let d : USize := n.toUSize - 5
  s!"{a} {b} {c} {b >>> 60} {a.toNat + 1} {hash n} {hash (n, "x")} {b.toUInt8} {d % 1000} {mixHash 3 b}"

public def hashing (n : Nat) : String := Id.run do
  let mut m : Std.HashMap String Nat := {}
  for i in [0:n] do m := m.insert s!"k{i % 17}" (i * i)
  let mut t : Std.TreeMap Nat String := {}
  for i in [0:n] do t := t.insert ((i * 37) % 101) s!"v{i}"
  return s!"{m.size} {m.get? "k3"} {m.getD "zz" 9} {t.size} {t.toList.take 4} {m.contains "k16"}"

public def json (n : Nat) : String :=
  let j := Lean.Json.mkObj [("n", Lean.toJson n), ("xs", Lean.toJson (List.range (n % 5))),
    ("s", "a\"b\n"), ("f", Lean.Json.num ⟨31415, 4⟩), ("o", Lean.Json.null), ("b", true)]
  let back := match Lean.Json.parse j.compress with
    | .ok v => toString (v.getObjValD "n") ++ toString (v == j)
    | .error e => e
  j.compress ++ back ++ toString (compare (Lean.JsonNumber.mk 2 0) ⟨3, 0⟩ == .lt) ++ j.pretty

public def options (n : Nat) : String :=
  let f (k : Nat) : Except String Nat := if k % 2 = 0 then pure (k / 2) else throw s!"odd {k}"
  let g : Except String Nat := do let a ← f n; let b ← f a; return a + b
  let h : Option Nat := do let x ← (List.range n).find? (· > 3); guard (x < 100); pure (x * 2)
  s!"{repr g} {h} {(f 7).toOption} {repr (n, some "x", [1.5, 2.25], #[(1 : Int), -2])}"

public def names (n : Nat) : String :=
  let nm := (`Lean.Meta).str s!"x{n}" |>.num n
  s!"{nm} {nm.getPrefix} {nm.isAtomic} {nm.hash % 997} {repr nm} {nm == nm.getPrefix} {nm.components.length}"

public structure Point where
  x : Nat
  y : Int
  tag : UInt8
  ok : Bool
  deriving Repr, BEq, Hashable, Ord

public inductive Tree where
  | leaf
  | node (l : Tree) (v : Point) (r : Tree)
  deriving Repr, BEq

public def build : Nat → Tree
  | 0 => .leaf
  | k + 1 => .node (build (k / 2)) ⟨k, 3 - k, k.toUInt8, k % 2 = 0⟩ (build (k / 3))

public def structures (n : Nat) : String :=
  let t := build n
  let rec size : Tree → Nat
    | .leaf => 0
    | .node l _ r => size l + 1 + size r
  let p : Point := ⟨n, -4, 9, true⟩
  s!"{size t} {repr (build 2)} {t == build n} {t == build (n + 1)} {repr { p with y := 5 }} {hash p % 1009} {repr (compare p { p with ok := false })}"

public def thunks (n : Nat) : String :=
  let t := Thunk.mk fun _ => (List.range n).foldl (· + ·) 0
  let f := fun (a b c : Nat) => a + b * c
  let g := f n
  toString (t.get + t.get) ++ toString ((List.range 4).map (g 2)) ++ toString (Function.comp (· + 1) (· * 2) n)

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
                 Float.fma x y x, a.toFloat, (Float.ofInt (-(big : Int)))].map (·.toBits)
  let frex := (x.frExp.1.toBits, x.frExp.2)
  let ints := [x.toInt8.toInt, (x * 1000).toInt8.toInt, (x * -1000).toInt16.toInt,
               nan.toInt32.toInt, (x * 1e30).toInt64.toInt, (y * 1e9).toISize.toInt,
               a.toInt8.toInt, (a * 1e20).toInt32.toInt]
  let words := [(x * 100).toUInt8.toNat, (a * 300).toUInt16.toNat, nan.toUInt64.toNat]
  s!"{bits32} {bits64} {frex} {ints} {words} {decide (a < b)} {a == b} {a.isNaN} {(a/0).isInf}"

/-- Files, directories, handles and streams in a fresh temporary
directory: writing, appending, reading back by lines and by handle, a
read-write handle that writes after a line it read, renames, listings,
metadata, captured standard output, and errors as Lean words them. -/
public def files (n : Nat) : IO String := do
  let dir ← IO.FS.createTempDir
  let hide (s : String) := s.replace dir.toString "DIR"
  let p := dir / "a.txt"
  IO.FS.writeFile p (String.join (List.replicate (n % 9) "line\n") ++ "tail")
  let h ← IO.FS.Handle.mk p .append
  h.putStr s!"more{n}"
  h.flush
  let lines ← IO.FS.lines p
  let rw ← IO.FS.Handle.mk p .readWrite
  let first ← rw.getLine
  rw.write "LINE".toUTF8
  rw.rewind
  let all ← rw.readToEnd
  let md ← p.metadata
  let held ← IO.FS.Handle.mk p .read
  let other ← IO.FS.Handle.mk p .read
  held.lock
  let busy ← other.tryLock
  held.unlock
  let free ← other.tryLock
  other.unlock
  let tr ← IO.FS.Handle.mk p .readWrite
  discard tr.getLine
  tr.truncate
  let cut ← IO.FS.readFile p
  IO.FS.createDirAll (dir / "sub" / "deep")
  IO.FS.writeFile (dir / "sub" / "b") "x"
  IO.FS.rename (dir / "sub" / "b") (dir / "sub" / "c")
  let names := ((← (dir / "sub").readDir).map (·.fileName)).qsort (· < ·)
  let kinds := (← [dir / "sub", p, dir / "none"].mapM (·.isDir))
  let missing ← try discard <| IO.FS.readFile (dir / "nope"); pure "found"
    catch e => pure (hide (toString e))
  let notEmpty ← try IO.FS.removeDir (dir / "sub"); pure "removed"
    catch e => pure (hide (toString e))
  let already ← try IO.FS.createDir (dir / "sub"); pure "created"
    catch e => pure (hide (toString e))
  let (out, ()) ← IO.FS.withIsolatedStreams do
    IO.println s!"captured {n}"
    IO.eprint "and errors"
  let home := (← IO.getEnv "HOME").isSome
  let unset := (← IO.getEnv "LEANOX_SURELY_UNSET").isNone
  let t₀ ← IO.monoNanosNow
  let t₁ ← IO.monoNanosNow
  IO.FS.removeDirAll dir
  let gone := !(← dir.pathExists)
  return s!"{lines} {first.length} {all} {busy} {free} [{cut}] {md.byteSize} {repr md.type} {md.numLinks} " ++
    s!"{names} {kinds} [{missing}] [{notEmpty}] [{already}] [{out}] {home} {unset} " ++
    s!"{decide (t₀ ≤ t₁)} {gone} {System.Platform.isOSX} {System.Platform.isWindows} {Lean.versionString}"

/-- A tree of tasks that each wait for their children: 3^d tasks, more
waiting at once than any fixed pool has workers. -/
public def nestedSum : Nat → Nat
  | 0 => 1
  | d + 1 =>
    let ts := (List.range 3).map fun _ => Task.spawn fun _ => nestedSum d
    ts.foldl (· + ·.get) 0

def fibTask : Nat → Task Nat
  | 0 => .pure 0
  | 1 => .pure 1
  | n + 2 => (fibTask n).bind fun a => (fibTask (n + 1)).map (a + ·)

/-- Tasks, promises and locks: nested waits, map and bind chains, IO tasks
that fail, promises resolved from outside, waiting for the first of
several, cooperative cancellation, a contended mutex and a condition
variable. -/
public def tasks (n : Nat) : IO String := do
  let nested := nestedSum (n % 6)
  let fib := (fibTask (n % 16)).get
  let squares := (List.range 40).map fun i => Task.spawn fun _ => i * i + n
  let sum := squares.foldl (· + ·.get) 0
  let io ← IO.asTask (pure (n + 1))
  let failing ← IO.asTask (throw (IO.userError s!"boom {n}") : IO Nat)
  let mapped ← IO.mapTask (fun | .ok v => pure (v * 2) | .error e => throw e) io
  let bound ← IO.bindTask io fun
    | .ok v => IO.asTask (pure (v + 100))
    | .error e => throw e
  let shown (r : Except IO.Error Nat) := match r with
    | .ok v => s!"ok {v}" | .error e => s!"error {e}"
  let outcomes := [← IO.wait io, ← IO.wait failing, ← IO.wait mapped, ← IO.wait bound].map shown
  let p ← IO.Promise.new
  let waiter := p.result?.map fun r => r.getD 0 + 1
  p.resolve (n * 3)
  let never : IO.Promise Nat ← IO.Promise.new
  let first ← IO.waitAny [never.result?.map (·.getD 0), .pure (n + 7)]
  -- Held until here: Lean resolves a promise to none once nothing holds it.
  never.resolve 0
  let spinner ← IO.asTask do
    while !(← IO.checkCanceled) do pure ()
    return 7
  IO.cancel spinner
  let spun ← IO.wait spinner
  let state ← IO.getTaskState spinner
  let m ← Std.Mutex.new 0
  let adders ← (List.range 50).mapM fun i => IO.asTask (m.atomically (modify (· + i)))
  for t in adders do discard <| IO.wait t
  let total ← m.atomically get
  let cv ← Std.Condvar.new
  let gate ← Std.Mutex.new 0
  let consumer ← IO.asTask (gate.atomicallyOnce cv (return (← get) ≥ 10) get)
  for _ in [0:10] do
    gate.atomically (modify (· + 1))
    cv.notifyAll
  let consumed ← IO.wait consumer
  return s!"{nested} {fib} {sum} {outcomes} {waiter.get} {first} {shown spun} " ++
    s!"{repr state} {total} {shown consumed}"

/-- Child processes: captured output and exit codes, input fed to a child,
a working directory, environment changes, an empty environment, a child
killed while it runs, and a command that does not exist. -/
public def processes (n : Nat) : IO String := do
  let shown (o : IO.Process.Output) := s!"{o.exitCode}:{o.stdout.trimAscii}:{o.stderr.trimAscii}"
  let echo ← IO.Process.output { cmd := "echo", args := #["hello", toString n] }
  let shell ← IO.Process.output { cmd := "sh", args := #["-c", s!"echo out; echo err >&2; exit {n % 7}"] }
  let fed ← IO.Process.output { cmd := "cat" } (some s!"fed {n}\nsecond line\n")
  let dir ← IO.FS.createTempDir
  let pwd ← IO.Process.output { cmd := "pwd", cwd := dir }
  let here := pwd.stdout.trimAscii.toString == (← IO.FS.realPath dir).toString
  IO.FS.removeDirAll dir
  let changes := #[("LEANOX_A", some s!"a{n}"), ("HOME", none)]
  let env ← IO.Process.output
    { cmd := "sh", args := #["-c", "echo ${LEANOX_A:-unset}-${HOME:+home}"], env := changes }
  let clean ← IO.Process.output
    { cmd := "/bin/sh", args := #["-c", "echo ${PATH:-nopath}"], inheritEnv := false }
  let sleeper ← IO.Process.spawn { cmd := "sleep", args := #["30"] }
  let running := (← sleeper.tryWait).isNone
  sleeper.kill
  let killed ← sleeper.wait
  let missing ← IO.Process.output { cmd := "leanox-no-such-command" }
  let lost ← IO.Process.output { cmd := "echo", cwd := some "/leanox-no-such-directory" }
  return s!"{shown echo} {shown shell} [{shown fed}] {here} {shown env} {shown clean} " ++
    s!"{running} {killed} [{shown missing}] [{shown lost}]"

/-- Odds and ends of the runtime: modular powers, positions in UTF-8
text, slices, network addresses as libuv parses and prints them, and the
build's constants. -/
public def runtimeMisc (n : Nat) : String :=
  let s := s!"aé𝔸{n}"
  let positions := (List.range (s.utf8ByteSize + 2)).map fun i =>
    let p : String.Pos.Raw := ⟨i⟩
    (p.isValid s, p.get? s)
  let sl := (s.toSlice.drop 1)
  let sl2 := ("xy" ++ s).toSlice.drop 3
  let v6 := ["::", "::1", "::2", "::ffff:1.2.3.4", "::1.2.3.4", "1::", "1:0:0:2:0:0:0:3",
    "1:0:0:0:2:0:0:3", "0:0:1:0:0:0:0:0", "fe80::1%eth0", "ABCD:EF01::", "1:2:3:4:5:6:7:8",
    "1:2:3:4:5:6:7::", "::1:2:3:4:5:6:7", "1:2:3:4:5:6:1.2.3.4", ":::", "1:::2", "1::2::3",
    "12345::", "1:2:3:4:5:6:7:8:9", ":1::", "1::2:", "", "g::", "::ffff:01.2.3.4",
    s!"{n % 7}::{n}"].map fun a => (Std.Net.IPv6Addr.ofString a).map toString
  let v4 := ["1.2.3.4", "0.0.0.0", "255.255.255.255", "256.0.0.1", "1.2.3", "1.2.3.4.5",
    "01.2.3.4", "1..2.3", "", "a.b.c.d", s!"{n % 256}.{n % 13}.0.1"].map fun a =>
      (Std.Net.IPv4Addr.ofString a).map toString
  s!"{Nat.powMod (n + 2) (n * 31 + 5) 1000003} {Nat.powMod 7 n 0} {Nat.powMod n 0 1} " ++
  s!"{positions} {sl.hash == sl.copy.hash} {decide (sl < sl2)} {decide (sl2 < sl)} " ++
  s!"{v6} {v4} {Lean.githash}"

/-- Pointer identity: a value is the same object as itself and not as a
different value, and a set keyed by address finds exactly its members. -/
public unsafe def identities (n : Nat) : String :=
  let xs := (List.range (n % 5 + 2)).map fun i => (i + n, s!"v{i}")
  let a := xs.toArray
  let b := a.map fun (i, s) => (i + 1, s)
  let set := ((a.toList ++ b.toList).foldl (fun s x => s.insert x) (Lean.mkPtrSet : Lean.PtrSet (Nat × String)))
  let found := a.toList.all set.contains && b.toList.all set.contains
  let fresh := (n + 1000, s!"w{n}")
  s!"{ptrEq a a} {ptrEq a b} {ptrEq xs xs} {ptrEq a[0]! b[0]!} {found} {set.contains fresh} " ++
  s!"{ptrAddrUnsafe a == ptrAddrUnsafe a} {ptrAddrUnsafe a != ptrAddrUnsafe b}"

open Lean in
/-- Expressions: Lean's natively implemented operations on terms, shown
through a printer of our own (dbgToString is not implemented yet). -/
public def expressions (n : Nat) : String :=
  let rec pp : Expr → String
    | .bvar i => s!"#{i}"
    | .fvar f => s!"%{f.name}"
    | .mvar m => s!"?{m.name}"
    | .sort l => s!"Sort({l})"
    | .const c ls => s!"{c}.\{{ls}}"
    | .app f a => s!"({pp f} {pp a})"
    | .lam x d b bi => s!"(fun {x}:{pp d}{repr bi} => {pp b})"
    | .forallE x d b _ => s!"(Pi {x}:{pp d}, {pp b})"
    | .letE x t v b nd => s!"(let {x}:{pp t}:={pp v}{nd}; {pp b})"
    | .lit (.natVal k) => s!"{k}"
    | .lit (.strVal t) => s!"{t.quote}"
    | .mdata d e => s!"[{d}]{pp e}"
    | .proj s i e => s!"{pp e}.{s}.{i}"
  let u := Level.param `u
  let lv := Level.max (.succ u) (.imax (.param `v) .zero)
  let f := mkConst `f [u, lv]
  let x := mkFVar ⟨`x⟩
  let y := mkFVar ⟨`y⟩
  let m := mkMVar ⟨`m⟩
  let body := mkAppN f #[.bvar 0, .bvar 1, .bvar (n % 4 + 2), x, mkNatLit n]
  let lam := mkLambda `a .implicit (mkSort lv) (mkForall `b .default (.bvar 0) body)
  let lt := mkLet `c (.bvar 0) (mkStrLit s!"s{n}") (mkApp (.bvar 0) (.bvar 3)) (n % 2 == 0)
  let md := mkMData (MData.empty.insert `k (.ofNat n) |>.insert `b (.ofBool true)) (mkProj `P (n % 3) lt)
  let e := mkApp2 lam md (mkApp m y)
  let subst := #[x, y, mkNatLit 7, m]
  let i1 := body.instantiate1 y
  let ir := body.instantiateRev subst
  let ia := lt.instantiate subst
  let rr := body.instantiateRevRange 1 3 subst
  let ar := body.instantiateRange 0 2 subst
  let ab := ir.abstract #[x, m, y]
  let abr := ir.abstractRange 2 #[x, y, m]
  let lw := (mkApp (.bvar 5) (.bvar 2)).lowerLooseBVars 3 2
  let lf := lam.liftLooseBVars 0 (n % 3)
  let lam2 := mkLambda `z .default (mkSort lv) (mkForall `w .instImplicit (.bvar 0) body)
  let found := e.find? fun t => t.isFVar
  let foundExt := e.findExt? fun t => if t.isApp then .visit else if t.isMVar then .found else .done
  let replaced := e.replace fun t => if t == x then some (mkNatLit 99) else none
  let ord := [e, lam, lt, md, body, i1, ir, mkSort .zero, mkNatLit 3, mkStrLit "a", x, y, m, f]
  let pairs := ord.flatMap fun a => ord.map fun b => (a.lt b, Expr.quickLt a b, a == b)
  s!"{pp e}\n{pp i1}\n{pp ir}\n{pp ia}\n{pp rr}\n{pp ar}\n{pp ab}\n{pp abr}\n" ++
  s!"{pp lw}\n{pp lf}\n{(found.map pp)} {(foundExt.map pp)}\n{pp replaced}\n" ++
  s!"{e.hash} {lam.hash} {md.hash} {lt.approxDepth} {body.looseBVarRange} {e.hasFVar} {e.hasExprMVar} " ++
  s!"{lam == lam2} {lam.equal lam2} {lam.equal lam} {(lv == lv)} {(lv == .succ u)} " ++
  s!"{body.hasLooseBVar 1} {body.hasLooseBVar 9} {lam.hasLooseBVar 0} {e.hasLooseBVars} " ++
  s!"{(pairs.map fun (a, b, c) => s!"{if a then 1 else 0}{if b then 1 else 0}{if c then 1 else 0}") |> String.join}"

open Lean in
/-- Expressions as Lean's kernel prints them (Expr.dbgToString). -/
public def printed (n : Nat) : String :=
  let u := Level.param `u
  let x := mkFVar ⟨`x⟩
  let nat := mkConst ``Nat
  let f := mkConst `f [u, .succ (.succ .zero), .max u (.max (.param `v) (.succ u)), .imax (.mvar ⟨`w⟩) .zero]
  let es : List Expr := [
    mkSort .zero, mkSort (.succ .zero), mkSort (.succ u), mkSort (.max u (.succ (.succ .zero))),
    f, mkApp2 f x (mkApp f (.bvar n)),
    mkLambda `x .default nat (mkApp2 f (.bvar 0) x),
    mkLambda `a .implicit nat (mkLambda `b .instImplicit nat (mkLambda `c .strictImplicit nat (mkApp2 f (.bvar 2) (.bvar 0)))),
    mkForall `a .default nat nat, mkForall `a .default nat (mkForall `b .default nat (.bvar 1)),
    mkForall `a .implicit nat (mkForall `b .default (mkForall `c .default nat nat) (.bvar 1)),
    mkForall (.num `h n) .default nat (.bvar 0), mkLambda .anonymous .default nat (.bvar 0),
    mkLet `y nat (mkNatLit n) (mkApp f (.bvar 0)), mkLet `y nat (.lit (.natVal n)) (.bvar 0) (nondep := true),
    mkMData (MData.empty.insert `k (.ofNat n) |>.insert `b (.ofBool true) |>.insert `s (.ofString "q\"x")
      |>.insert `nm (.ofName `a.b)) x,
    mkProj `Prod n (mkApp f x), mkProj `Prod 0 x, .lit (.strVal s!"he said \"{n}\""),
    mkMVar ⟨.num `m n⟩, mkMVar ⟨`a.b⟩, mkFVar ⟨.str .anonymous ""⟩, mkConst (.num `c 3),
    mkLambda `f .default nat (mkLambda `f .default nat (mkApp (mkConst `f) (.bvar 1)))]
  "\n".intercalate (es.map toString)

open Lean in
/-- Metavariable instantiation (instantiateMVars) over a hand-built
context: direct assignments, assigned heads applied to arguments, level
metavariables, and delayed assignments, resolvable or not, under
binders. -/
public def metavariables (n : Nat) : String :=
  let m (s : String) : MVarId := ⟨Name.mkSimple s⟩
  let fv (s : String) : Expr := .fvar ⟨Name.mkSimple s⟩
  let c (s : String) : Expr := .const (Name.mkSimple s) []
  let lv (s : String) : LMVarId := ⟨Name.mkSimple s⟩
  let nat := c "Nat"
  let mctx : MetavarContext := {}
  let eA := [
    (m "a", mkApp (c "f") (.mvar (m "b"))),
    (m "b", mkApp2 (c "k") (mkNatLit n) (.mvar (m "free"))),
    (m "g", mkLambda `x .default nat (mkLambda `y .default nat (mkApp2 (c "g") (.bvar 1) (.bvar 0)))),
    (m "p", mkApp3 (c "h") (fv "x1") (fv "x2") (.mvar (m "a"))),
    (m "lam", mkLambda `t .default nat (mkApp2 (c "plus") (.bvar 0) (fv "x1"))),
    (m "s", .sort (.mvar (lv "u"))),
    (m "p2", mkLambda `r .default nat (mkApp3 (c "h") (fv "x2") (.bvar 0) (mkApp (fv "x1") (.mvar (m "b2"))))),
    (m "b2", mkApp (c "B") (fv "x2"))]
  let mctx := eA.foldl (fun m (k, v) => { m with eAssignment := m.eAssignment.insert k v }) mctx
  let mctx := { mctx with lAssignment := mctx.lAssignment.insert (lv "u") (.succ (.mvar (lv "v")))
                                         |>.insert (lv "v") (.max (.param `w) (.succ .zero)) }
  let d (fvars : Array Expr) (p : String) : DelayedMetavarAssignment := { fvars, mvarIdPending := m p }
  let mctx := { mctx with dAssignment := mctx.dAssignment.insert (m "d") (d #[fv "x1", fv "x2"] "p")
                                        |>.insert (m "d2") (d #[fv "x1"] "q")
                                        |>.insert (m "d3") (d #[fv "x1"] "lam")
                                        |>.insert (m "d4") (d #[fv "x1", fv "x2"] "p2") }
  let es : List Expr := [
    .mvar (m "a"),
    mkApp2 (.mvar (m "g")) (mkNatLit 1) (.mvar (m "a")),
    mkApp (.mvar (m "g")) (fv "z"),
    .mvar (m "s"),
    .const `C [.mvar (lv "u"), .param `p, .imax (.mvar (lv "v")) .zero],
    mkApp3 (.mvar (m "d")) (c "u1") (c "u2") (c "u3"),
    mkLambda `z .default nat (mkApp2 (.mvar (m "d")) (.bvar 0) (mkApp (c "s") (.bvar 0))),
    mkApp (.mvar (m "d")) (c "only"),
    mkApp (.mvar (m "d2")) (c "u"),
    mkApp2 (.mvar (m "d3")) (mkLambda `q .default nat (.bvar (n % 2))) (mkNatLit 5),
    mkLet `l nat (.mvar (m "a")) (mkApp (.bvar 0) (.mvar (m "b"))),
    mkProj `P 0 (mkMData MData.empty (.mvar (m "free"))),
    mkLambda `z .default nat (mkApp2 (.mvar (m "d4")) (.bvar 0) (mkApp (c "s") (.bvar 0))),
    mkLambda `z .default nat (mkLambda `w .default nat
      (mkApp3 (.mvar (m "d4")) (mkLambda `t .default nat (mkApp2 (.bvar 0) (.bvar 2) (.bvar 1))) (.bvar 0) (mkNatLit n))),
    mkApp2 (.mvar (m "d4")) (mkApp2 (.mvar (m "d4")) (c "i") (c "j")) (fv "x1")]
  let (out, mctx') := es.foldl (fun (acc, mctx) e =>
    let (e', mctx) := instantiateMVarsCore mctx e
    (acc ++ [toString e'], mctx)) ([], mctx)
  let after := ["a", "b", "p"].map fun s => (mctx'.eAssignment.find? (m s)).map toString
  let lafter := ["u", "v"].map fun s => (mctx'.lAssignment.find? (lv s)).map toString
  "\n".intercalate out ++ s!"\n{after}\n{lafter}"

open Std.Internal.UV in
/-- Timers of Lean's event loop: one-shot, repeating, stopped, cancelled
and reset, observed through the promises they resolve. -/
public def timers (n : Nat) : IO String := do
  let ms := (n % 3 + 1).toUInt64 * 10
  let once ← Timer.mk ms false
  let p ← once.next
  let r ← IO.wait p.result?
  let again ← once.next
  let sameAfter := (← IO.hasFinished again.result?)
  let rep ← Timer.mk ms true
  let r0 ← rep.next
  let _ ← IO.wait r0.result?
  let r1 ← rep.next
  let _ ← IO.wait r1.result?
  let r2 ← rep.next
  let fresh := !(← IO.hasFinished r2.result?)
  rep.stop
  let r3 ← rep.next
  let stopped ← Timer.mk ms false
  let s ← stopped.next
  stopped.stop
  let s2 ← stopped.next
  -- Leave time to cancel even when the interpreter is preempted.
  let canceled ← Timer.mk (ms * 5) false
  let c ← canceled.next
  canceled.cancel
  let c2 ← canceled.next
  let _ ← IO.wait c2.result?
  let late ← Timer.mk (ms * 4) false
  let start ← IO.monoMsNow
  let l ← late.next
  IO.sleep (ms * 2).toUInt32
  late.reset
  let _ ← IO.wait l.result?
  let waited := (← IO.monoMsNow) - start
  IO.sleep (ms * 3).toUInt32
  -- A promise the timer dropped never fires; Lean's reference counts may
  -- resolve it to none as soon as nothing holds it, the collector later.
  let fired (t : Task (Option Unit)) : IO Bool := do
    if ← IO.hasFinished t then return (← IO.wait t).isSome else return false
  let silent := [← fired r3.result?, ← fired s.result?, ← fired s2.result?, ← fired c.result?]
  -- The reset restarts the countdown: about 60 ms in all, against 40
  -- without it; monoMsNow rounds down, so compare with a margin.
  return s!"{r.isSome} {sameAfter} {fresh} {silent} {decide (waited ≥ (ms * 5).toNat)}"

open Std.Internal.UV.TCP Std.Net in
/-- TCP sockets of Lean's event loop over the loopback interface: an
echo, accepting with and without waiting, end of stream after shutdown,
addresses, and a refused connection. -/
public def sockets (n : Nat) : IO String := do
  let await {α} (p : IO.Promise (Except IO.Error α)) : IO α := do
    match ← IO.wait p.result? with
    | some (.ok v) => pure v
    | some (.error e) => throw e
    | none => throw (.userError "dropped")
  let loopback : IPv4Addr := ⟨#v[127, 0, 0, 1]⟩
  let server ← Socket.new
  server.bind (.v4 ⟨loopback, 0⟩)
  server.listen 16
  let .v4 here ← server.getSockName | throw (.userError "not v4")
  let none? ← match ← server.tryAccept with
    | .ok none => pure true
    | _ => pure false
  let client ← Socket.new
  client.noDelay
  client.keepAlive 1 30
  let connected ← client.connect (.v4 ⟨loopback, here.port⟩)
  await connected
  let ready ← server.waitAcceptable
  await ready
  let .ok (some conn) ← server.tryAccept | throw (.userError "no connection")
  let msg := s!"hello {n}"
  await (← client.send #[msg.toUTF8, " and more".toUTF8])
  let readAll (s : Socket) (acc : ByteArray) (want : Nat) : IO ByteArray := do
    let mut acc := acc
    for _ in [0:64] do
      if acc.size ≥ want then break
      match ← await (← s.recv? 4096) with
      | some b => acc := acc ++ b
      | none => break
    return acc
  let got ← readAll conn .empty (msg.length + 9)
  await (← conn.send #[(String.fromUTF8! got).toUpper.toUTF8])
  let back ← readAll client .empty got.size
  await (← client.shutdown)
  let eof ← await (← conn.recv? 16)
  let .v4 peer ← conn.getPeerName | throw (.userError "not v4")
  let refused ← Socket.new
  let err ← try await (← refused.connect (.v4 ⟨loopback, 1⟩)); pure "connected" catch e => pure (toString e)
  return s!"{none?} {String.fromUTF8! got} | {String.fromUTF8! back} | {eof.isNone} {peer.addr} {decide (peer.port ≠ here.port)} {err}"

/-- Values and effects of module initialization. -/
initialize seeded : Nat ← pure (6 * 7)
initialize registry : IO.Ref (Array String) ← IO.mkRef #["first"]
initialize registry.modify (·.push s!"second {seeded}")

public def initialized (n : Nat) : IO String := do
  return s!"{seeded + n} {← registry.get} {← IO.initializing}"

/-- Lean's own .olean reading: module data in compacted regions. -/
public def oleans (n : Nat) : IO String := do
  let root := ((← IO.Process.run { cmd := "lean", args := #["--print-prefix"] }).splitOn "\n").head!
  let (mod, _) ← Lean.readModuleData s!"{root}/lib/lean/Init/Prelude.olean"
  let k := n % mod.constNames.size
  let c := mod.constants[k]!
  let names := (mod.constNames.extract k (k + 3)).toList
  let entries := mod.entries.foldl (fun s (_, es) => s + es.size) 0
  return s!"{mod.isModule} {mod.imports.size} {mod.constNames.size} {mod.constants.size} {names} {c.name} {c.levelParams} {c.type.dbgToString} {c.type.hash} {c.type.approxDepth} {entries} {mod.extraConstNames.size}"

/-- Lean's importModules: an environment from .olean files. -/
public def imported (n : Nat) : IO String := do
  let root := ((← IO.Process.run { cmd := "lean", args := #["--print-prefix"] }).splitOn "\n").head!
  Lean.initSearchPath root
  let env ← Lean.importModules #[{ module := `Init.Prelude }] {}
  let names := env.constants.toList.map (·.1) |>.toArray |>.qsort Lean.Name.lt
  let name := names[n % names.size]!
  let some c := env.find? name | return s!"missing {name}"
  return s!"{names.size} {env.header.moduleNames} {name} {c.type.dbgToString} {(env.getModuleIdxFor? name).map (·.toNat)}"

/-- A dropped promise resolves its `result?` to none, on the main thread
and inside a pool task; one resolved first keeps its value. -/
public def droppedPromises (n : Nat) : IO String := do
  let lost : Task (Option Nat) ← do
    let p ← IO.Promise.new (α := Nat)
    pure p.result?
  let kept : Task (Option Nat) ← do
    let p ← IO.Promise.new (α := Nat)
    p.resolve n
    pure p.result?
  let inner ← IO.asTask do
    let p ← IO.Promise.new (α := Nat)
    let t := p.result?
    return (← IO.wait t).isNone
  return s!"{lost.get} {kept.get} {inner.get.toOption}"

open Lean in
/-- Compare the actual returned syntax, including binder names and annotations. -/
public def kernelQueries (n : Nat) : IO String := do
  let env ← mkEmptyEnvironment
  let u := Level.param `u
  let a := Expr.sort u
  let x : FVarId := ⟨.num `x n⟩
  let y : FVarId := ⟨`y⟩
  let z : FVarId := ⟨`z⟩
  let lctx := ({} : LocalContext).mkLocalDecl x `x (.sort (.succ u))
  let lctx := lctx.mkLetDecl y `y (.sort (.succ u)) a
  let lctx := lctx.mkLetDecl z `z (.sort (.succ u)) a true
  let ty := Expr.fvar x
  let lam := Expr.lam `A (.sort (.succ u)) (.lam `arg (.bvar 0) (.bvar 0) .instImplicit) .implicit
  let pi := Expr.forallE `A (.sort (.succ u))
    (.forallE `arg (.bvar 0) (.bvar 1) .instImplicit) .implicit
  let .ok env := env.addDeclCore 0 0 (.axiomDecl
    { name := `idLike, levelParams := [`v], type := pi.instantiateLevelParams [`u] [.param `v],
      isUnsafe := false }) none | return "declaration failed"
  let mark := fun (e : Expr) => Expr.mdata (KVMap.empty.insert `origin (.ofNat n)) e
  let marked := Expr.lam `A (.sort (.succ u)) (.lam `x (mark (.bvar 0)) (.bvar 0) .default) .default
  let tagged : FVarId := ⟨`tagged⟩
  let lctx := lctx.mkLocalDecl tagged `tagged (mark (mark ty))
  let check := Kernel.check env lctx
  let reduce := Kernel.whnf env lctx
  let same := Kernel.isDefEq env lctx
  let matchesExpr := fun (r : Except Kernel.Exception Expr) e =>
    match r with
    | .ok t => Expr.equal t e
    | .error _ => false
  let results := [
    matchesExpr (check (.fvar tagged)) (mark (mark ty)),
    matchesExpr (check (.app marked ty)) (.forallE `x (mark ty) (mark ty) .default),
    matchesExpr (reduce (.app marked ty)) (.lam `x (mark ty) (.bvar 0) .default),
    matchesExpr (reduce (mark marked)) marked,
    matchesExpr (reduce (mark (.fvar y))) a,
    (same (mark ty) ty).toOption == some true,
    matchesExpr (check (.const `idLike [u])) pi,
    matchesExpr (check (.app (.const `idLike [u]) ty)) (.forallE `arg ty ty .instImplicit),
    (check (.const `idLike [])).toOption.isNone,
    matchesExpr (check lam) pi,
    matchesExpr (check (.app lam ty)) (.forallE `arg ty ty .instImplicit),
    matchesExpr (check ty) (.sort (.succ u)),
    matchesExpr (check (.fvar y)) (.sort (.succ u)),
    matchesExpr (reduce (.app lam ty)) (.lam `arg ty (.bvar 0) .instImplicit),
    matchesExpr (reduce (.fvar y)) a,
    matchesExpr (reduce (.fvar z)) a,
    (same (.fvar y) a).toOption == some true, (same (.fvar z) a).toOption == some true,
    (check (.fvar ⟨`missing⟩)).toOption.isNone,
    (check (.app a a)).toOption.isNone,
    (check (.const `absent [])).toOption.isNone ]
  return s!"{results}"

/-- The kernel: declarations accepted and refused, by Lean's kernel and
by LeanOx's through the bridge. Only acceptance is compared; LeanOx
reports other errors as plain messages. -/
public def kernelAdds (n : Nat) : IO String := do
  let env ← Lean.mkEmptyEnvironment
  let a : Lean.Expr := .const `A []
  let decls : List Lean.Declaration := [
    .axiomDecl { name := `A, levelParams := [], type := .sort 1, isUnsafe := false },
    .axiomDecl { name := `a, levelParams := [], type := a, isUnsafe := false },
    .defnDecl { name := `f, levelParams := [], type := .forallE `x a a .default,
                value := .lam `x a (.bvar 0) .default, hints := .abbrev, safety := .safe, all := [`f] },
    .defnDecl { name := `g, levelParams := [], type := a,
                value := .sort 0, hints := .abbrev, safety := .safe, all := [`g] },
    .thmDecl { name := `t, levelParams := [], type := .sort 0, value := .sort 0, all := [`t] },
    .axiomDecl { name := `A, levelParams := [], type := .sort 1, isUnsafe := false },
    .axiomDecl { name := `u, levelParams := [], type := a, isUnsafe := true },
    .defnDecl { name := `h, levelParams := [], type := a, value := .const `u [],
                hints := .abbrev, safety := .safe, all := [`h] },
    .defnDecl { name := .mkSimple s!"k{n}", levelParams := [`v], type := .sort (.succ (.param `v)),
                value := .sort (.param `v), hints := .regular 1, safety := .safe, all := [.mkSimple s!"k{n}"] }]
  let mut k := env.toKernelEnv
  let mut out := #[]
  for d in decls do
    match k.addDecl {} d with
    | .ok k' => k := k'; out := out.push "ok"
    | .error (.alreadyDeclared _ _) => out := out.push "already"
    | .error _ => out := out.push "refused"
  return s!"{out} {(k.find? (.mkSimple s!"k{n}")).isSome}"

open Lean in
private def describeConstant (k : Kernel.Environment) (n : Name) : String :=
  match k.find? n with
  | none => s!"{n}: missing"
  | some ci =>
    let base := s!"{n} {ci.levelParams} : {ci.type.dbgToString}"
    match ci with
    | .inductInfo v => s!"{base} [{v.numParams} {v.numIndices} {v.all} {v.ctors} {v.numNested} {v.isRec} {v.isReflexive} {v.isUnsafe}]"
    | .ctorInfo v => s!"{base} [{v.induct} {v.cidx} {v.numParams} {v.numFields}]"
    | .recInfo v => s!"{base} [{v.all} {v.numParams} {v.numIndices} {v.numMotives} {v.numMinors} {v.k}] " ++
        String.intercalate "; " (v.rules.map fun r => s!"{r.ctor} {r.nfields} {r.rhs.dbgToString}")
    | _ => base

open Lean in
/-- Inductive declarations, with every constant the kernel adds printed
in full: binder names and infos, flags, recursor rules. -/
public def inductiveAdds (n : Nat) : IO String := do
  let env ← Lean.mkEmptyEnvironment
  let ty : Expr := .sort 1
  let c (n : Name) : Expr := .const n []
  let pi (n : Name) (d b : Expr) : Expr := .forallE n d b .default
  let pii (n : Name) (d b : Expr) : Expr := .forallE n d b .implicit
  let u : Level := .param `u
  let decls : List Declaration := [
    -- An enumeration.
    .inductDecl [] 0 [{ name := `Color, type := ty, ctors := [{ name := `Color.red, type := c `Color }, { name := `Color.green, type := c `Color }] }] false,
    -- A recursive type.
    .inductDecl [] 0 [{ name := `N, type := ty, ctors := [{ name := `N.zero, type := c `N }, { name := `N.succ, type := pi `n (c `N) (c `N) }] }] false,
    -- A parameter and a universe.
    .inductDecl [`u] 1 [{ name := `L, type := pi `α (.sort (.succ u)) (.sort (.succ u)), ctors := [{ name := `L.nil, type := pii `α (.sort (.succ u)) (.app (.const `L [u]) (.bvar 0)) },
                { name := `L.cons, type := pii `α (.sort (.succ u))
                    (pi `head (.bvar 0) (pi `tail (.app (.const `L [u]) (.bvar 1)) (.app (.const `L [u]) (.bvar 2)))) }] }] false,
    -- A proposition with one constructor and no fields: K-like.
    .inductDecl [] 0 [{ name := `T, type := .sort 0, ctors := [{ name := `T.intro, type := c `T }] }] false,
    -- An indexed family in Prop.
    .inductDecl [] 0 [{ name := `Ev, type := pi `n (c `N) (.sort 0), ctors := [{ name := `Ev.zero, type := .app (c `Ev) (c `N.zero) },
                { name := `Ev.step, type := pii `n (c `N) (pi `h (.app (c `Ev) (.bvar 0))
                    (.app (c `Ev) (.app (c `N.succ) (.app (c `N.succ) (.bvar 1))))) }] }] false,
    -- A reflexive type.
    .inductDecl [] 0 [{ name := `W, type := ty, ctors := [{ name := `W.leaf, type := c `W }, { name := `W.node, type := pi `f (pi `i (c `N) (c `W)) (c `W) }] }] false,
    -- Mutual types.
    .inductDecl [] 0 [
      { name := `Even, type := ty, ctors := [{ name := `Even.zero, type := c `Even }, { name := `Even.succ, type := pi `o (c `Odd) (c `Even) }] },
      { name := `Odd, type := ty, ctors := [{ name := `Odd.succ, type := pi `e (c `Even) (c `Odd) }] }] false,
    -- Nested: a tree whose children are an L of trees.
    .inductDecl [] 0 [{ name := `Tr, type := ty, ctors := [{ name := `Tr.node, type := pi `label (c `N) (pi `children (.app (.const `L [.zero]) (c `Tr)) (c `Tr)) }] }] false,
    -- Nested twice.
    .inductDecl [] 0 [{ name := `R2, type := ty, ctors := [{ name := `R2.mk, type := pi `rows (.app (.const `L [.zero]) (.app (.const `L [.zero]) (c `R2))) (c `R2) }] }] false,
    -- Refused: a negative occurrence.
    .inductDecl [] 0 [{ name := `Bad, type := ty, ctors := [{ name := `Bad.mk, type := pi `f (pi `x (c `Bad) (c `N)) (c `Bad) }] }] false,
    -- Refused: the constructor returns another type.
    .inductDecl [] 0 [{ name := `Bad2, type := ty, ctors := [{ name := `Bad2.mk, type := c `N }] }] false]
  let mut k := env.toKernelEnv
  let mut out := #[]
  for d in decls do
    match k.addDecl {} d with
    | .ok k' =>
      k := k'
      for name in d.getNames ++ [`Even.rec, `Odd.rec, `Tr.rec_1, `R2.rec_1, `R2.rec_2] do
        if (k.find? name).isSome then out := out.push (describeConstant k name)
      for name in d.getTopLevelNames do
        match mkCasesOnImp k name with
        | .ok (.defnDecl v) =>
          out := out.push s!"{v.name} {v.levelParams} : {v.type.dbgToString} := {v.value.dbgToString} {v.safety == .safe}"
        | .ok _ => out := out.push "casesOn: not a definition"
        | .error _ => out := out.push "casesOn: refused"
    | .error (.alreadyDeclared _ _) => out := out.push "already"
    | .error _ => out := out.push "refused"
  return s!"{n}\n" ++ String.intercalate "\n" out.toList.eraseDups

structure Saved where
  name : Lean.Name
  nats : Array Nat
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
  let v : Saved := { name := `Foo.bar ++ .mkNum `x n, nats := #[n, 2^70 + n, 0], text := shared, bytes := ⟨#[1, 2, n.toUInt8]⟩, x := n.toFloat / 4, pair := [(n, shared), (n+1, "b")], flag := n % 2 == 0 }
  let a := dir / "a.olean"
  let b := dir / "b.olean"
  let c ← Lean.CompactedRegion.save a `Probe.Saved v #[] none
  let _ ← Lean.CompactedRegion.save b `Probe.Saved (v.pair, shared) #[] (some c)
  let (w, r) ← Lean.CompactedRegion.read (α := Saved) a #[]
  let (p, _) ← Lean.CompactedRegion.read (α := List (Nat × String) × String) b #[r]
  IO.FS.removeDirAll dir
  return s!"{w.name} {w.nats} {w.text} {w.bytes.toList} {w.x} {w.pair} {w.flag} {p.1} {p.2}"
