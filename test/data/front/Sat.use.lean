import Sat

#eval forcedBit
#check forcedBit
#check satCongruence
#check satCongruence id
#check satCongruence id 3 4 rfl
#print axioms satCongruence

example (x : BitVec 8) : x + x = x <<< 1 := by
  rw [splitCarry, BitVec.xor_self, BitVec.and_self, BitVec.zero_add]

#print axioms splitCarry
