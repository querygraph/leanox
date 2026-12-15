module
public import Lean.Data.NameMap
public import Std.Data.HashMap.Basic
open Lean

public def scramble (n : Nat) : String := Id.run do
  let mut x := 1234567890123456789 + n.toUInt64
  let mut y := 1234567890 + n.toUInt32
  for i in [:n] do
    x := ((x ^^^ (x >>> 31)) * 0x9e3779b97f4a7c15) + i.toUInt64
    y := ((y ^^^ (y >>> 7)) * 0x9e3779b9) + x.toUInt32
  return s!"{x} {y}"

public def mapBench (n : Nat) : String := Id.run do
  let mut m : Std.HashMap Name Nat := {}
  let mut z := 0
  for i in [:n] do
    let k := Name.num (Name.str `Lean.Meta.Simp s!"x{i % 97}") (i % 4096)
    m := m.insert k i
    z := z + m.getD k 0
  return s!"{z} {m.size}"
