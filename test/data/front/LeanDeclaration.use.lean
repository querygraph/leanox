import LeanDeclaration

open Count

example (x y z : Tree) :
    leaves (pair (pair x y) z) = leaves x + leaves y + leaves z := by
  rw [leaves_pair, leaves_pair]

#check Tree.rec
#check Forest.rec
#check leaves
#check total
#reduce total (.cons (pair .leaf .leaf) (.cons .leaf .empty))
#print axioms leaves_pair
#check Step.parallel (.parts [.one, .one])
#check Step.rec
#check Batch.rec
#check Step.rec_1
