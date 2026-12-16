import Std

open Std.Time Std.Net Std.Tactic.BVDecide

theorem clearBits (x : BitVec w) : BVBinOp.eval .xor x x = 0 := by
  simp

def leapDay := PlainDate.ofYearMonthDayClip 2024 2 29
#guard PlainDate.ofEpochDay leapDay.toEpochDay == leapDay
#guard leapDay.addDays 1 == PlainDate.ofYearMonthDayClip 2024 3 1
#guard (PlainDate.ofYearMonthDay? 2023 2 29).isNone

def loopback := IPv4Addr.ofParts 127 0 0 1
#eval (IPv4Addr.ofString loopback.toString == some loopback,
       IPv4Addr.ofString "256.0.0.1" == none)
#eval (leapDay.toEpochDay, BVBinOp.eval .mul (253#8) (3#8))
#print axioms clearBits
