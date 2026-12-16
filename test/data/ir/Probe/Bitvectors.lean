module
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Basic

open Std.Tactic.BVDecide

/-- The bitblaster reads the hash stored by each constructor. Vary the
    leaves at runtime, including all three words of a wide literal. -/
public def bvHashes (n : Nat) : String :=
  let x : BVExpr 65 := .var n
  let y : BVExpr 130 := .const (BitVec.ofNat 130 (2^129 + (n + 1) * 2^68 + n))
  let pair : BVExpr 130 := .append x (.extract 1 65 y) rfl
  let copies : BVExpr 130 := .replicate 2 x rfl
  let shifts := [BVExpr.shiftLeft pair x, .shiftRight copies x, .arithShiftRight y x]
  let binary : List BVBinOp := [.and, .or, .xor, .add, .mul, .udiv, .umod]
  let unary : List BVUnOp := [.not, .rotateLeft n, .rotateRight n,
    .arithShiftRightConst n, .reverse, .clz, .cpop]
  let terms := [pair, copies, y] ++ shifts ++
    binary.map (fun op => .bin pair op y) ++ unary.map (fun op => .un op pair)
  toString (terms.map hash)
