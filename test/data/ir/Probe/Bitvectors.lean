module
public import Std.Tactic.BVDecide.Bitblast.EfficientEval

open Std.Tactic.BVDecide

/-- The bitblaster reads the hash stored by each constructor. Vary the
    leaves at runtime, including all three words of a wide literal. -/
public def bvEvaluate (n : Nat) : String :=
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
  -- Assign a wider value than the variable expects. The discarded bit
  -- leaves a zero shift at n = 0 and a shift past the width at n = 168.
  let assign := fun i => BVExpr.PackedBitVec.mk (BitVec.ofNat 70 (2^68 + i))
  let zero : BVExpr 130 := .const 0
  let edges := [BVExpr.bin y .udiv zero, .bin y .umod zero, .un .clz zero,
                .bin copies .add copies]
  let values := (terms ++ edges).map fun e =>
    (EfficientEval.BVExpr.evalEfficient assign e).toNat
  let bit : BVLogicalExpr := .literal (.getLsbD y 0)
  let indexed : BVLogicalExpr := .literal (.getLsbD y n)
  let lt : BVLogicalExpr := .literal (.bin pair .ult y)
  let eq : BVLogicalExpr := .literal (.bin copies .eq pair)
  let gates : List Gate := [.and, .xor, .beq, .or]
  let formulas := [bit, indexed, lt, eq, .ite bit (.not lt) eq] ++
    gates.map (fun g => .gate g bit lt)
  let results := formulas.map (EfficientEval.BVLogicalExpr.evalEfficient assign)
  s!"{terms.map hash} {values} {results}"
