import Std.Data.HashSet.Lemmas
import Std.Data.TreeSet.Lemmas

open Std

theorem hashInsertUnion (s t : HashSet Nat) (k : Nat) : k ∈ s.insert k ∪ t := by
  exact HashSet.mem_union_of_left HashSet.mem_insert_self

theorem treeInsertUnion (s t : TreeSet Nat) (k : Nat) : k ∈ s ∪ t.insert k := by
  simp

#print axioms hashInsertUnion
#print axioms treeInsertUnion
#check @HashSet.mem_erase
#check @TreeSet.mem_erase
