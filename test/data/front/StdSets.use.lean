import Std.Data.HashSet.Basic
import Std.Data.TreeSet.Basic

open Std

def seed := [7, 0, 9, 4, 7, 3, 11, 0, 6, 8, 2, 5, 1, 10]
def table := HashSet.ofList seed
def tree := seed.foldl (fun (s : TreeSet Nat) i => s.insert i) ∅

#eval (table.size, tree.size)
#eval (List.range 14).map fun k => ((table.erase 7).contains k, (tree.erase 7).contains k)
#eval ((tree.erase 4).insert 16).toList
#eval ((table.erase 3).insert 3).size
#check @HashSet.insert
#check @TreeSet.contains
