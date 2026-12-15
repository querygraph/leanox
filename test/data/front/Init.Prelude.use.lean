prelude
import Init.Prelude
set_option pp.all true
#check @Nat.add
#check @Nat.rec
#check @Quot.lift
#check @List.rec
#print axioms Nat.ne_of_beq_eq_false
#check @Monad
#check @EStateM.bind
#print Nat.ble
theorem t : Eq (Nat.add 2 3) 5 := rfl
#check @t
def f (n : Nat) : Nat := Nat.add n 1
#check @f
