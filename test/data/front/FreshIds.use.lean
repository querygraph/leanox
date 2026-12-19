import FreshIds
open Lean
#check @headerToImportRefs
#check @ImportRef.stx
#print ImportRef
#eval (headerToImportRefs ⟨.missing⟩).map (·.module)
