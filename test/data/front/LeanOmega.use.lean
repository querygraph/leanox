import LeanOmega

def checkedWords (i : Fin (2^128)) : Fin (2^64) × Fin (2^64) :=
  let h := splitOffset i.val i.isLt
  (⟨(offsetWords i.val).1, h.1⟩, ⟨(offsetWords i.val).2, h.2⟩)

#eval checkedWords ⟨2^64 - 1, by decide⟩
#eval checkedWords ⟨2^64, by decide⟩
#eval checkedWords ⟨2^128 - 1, by decide⟩

#print axioms chunkBounds
#print axioms twoChoices
#print axioms nextMultiple
#print axioms checkedWords
