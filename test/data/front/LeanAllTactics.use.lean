import LeanAllTactics

open Work

def cost (i : Nat) := (i + 1) * 4
def saved (i : Nat) := if i = 2 then some (cost 2) else none

#eval cached saved cost 2
#eval cached saved cost 5

example (i : Nat) : cached saved cost i = cost i := remember cost 2 i

example : cached saved cost 2 + cached saved cost 5 = 36 :=
  (two_jobs cost 2 2 5).trans (by decide)

#check cached_eq
#print axioms cached_eq
#print axioms remember
#print axioms two_jobs
