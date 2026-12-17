import Basics
#eval Color.red.next
#eval fib 20
#check @sum_append
#check @Tree.rec
#print axioms lin
#eval (Tree.node "x" []).size

#check @Branch.rec_1
noncomputable def Branch.depth : Branch → Nat :=
  @Branch.rec (fun _ => Nat) (fun _ => Nat) 0 (fun _ n => n + 1) (fun _ _ _ n => n)

example : (Branch.node (.mk 3 true (.node (.mk 1 false .leaf)))).depth = 2 := rfl

#check @ofObj.rec
example : Le 1 2 := .step (.refl 1)
theorem ofObj_apply {C : Type} {ι : Type} (X : ι → C) (i : ι) : ofObj X (X i) := ⟨i⟩
