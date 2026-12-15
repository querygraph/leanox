import Std.Data.HashSet
import Std.Data.TreeSet

open Std

theorem enumerateHash (s : HashSet Nat) : s.iter.toList = s.toList := by simp
theorem enumerateTree (s : TreeSet Nat) : s.iter.toList = s.toList := by simp

def keys := [7, 3, 11, 5, 3, 1, 8, 7]
def table := HashSet.ofList keys
def tree := TreeSet.ofList keys

#guard decide (HashSet.Equiv table (HashSet.ofList keys.reverse))
#guard decide (TreeSet.Equiv tree (TreeSet.ofList keys.reverse))
#guard !decide (TreeSet.Equiv tree (tree.erase 5))
#guard !decide (HashSet.Equiv table (table.erase 7))
#guard tree[3...<8].toList == [3, 5, 7]
#guard tree[7...=7].toList == [7]
#guard tree.iter.toList == [1, 3, 5, 7, 8, 11]
#guard table.iter.toList.length == tree.size

#eval tree[3...<8].toList
#print axioms enumerateHash
#print axioms enumerateTree
#check @TreeSet.getGE
