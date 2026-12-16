import Std.Data

open Std

theorem parseSigned (n : Nat) : ("-" ++ n.repr).toInt? = some (-(n : Int)) := by
  simp

def readings := [(3, "15"), (1, "-7"), (3, "-21"), (4, "?")]
def hashed := ExtHashMap.ofList readings
def sorted := ExtTreeMap.ofList readings

def readFrom (lookup : Nat → Option String) (i : Nat) :=
  (lookup i).bind String.toInt?

#guard [1, 2, 3, 4].map (readFrom hashed.get?) == [some (-7), none, some (-21), none]
#guard [1, 2, 3, 4].all fun k => hashed.get? k == sorted.get? k
#guard sorted.toList.map Prod.fst == [1, 3, 4]

def payload := "id:-21!".toUTF8.toByteSlice 3 6
#guard (String.fromUTF8? payload.toByteArray).bind String.toInt? == readFrom sorted.get? 3
#eval sorted.toList.map fun (k, s) => (k, s.toInt?)
#print axioms parseSigned
