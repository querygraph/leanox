import LeanRoot

#check nextWorker
#check nextWorker_lt
#print axioms nextWorker_lt

run_meta do
  let some decl := Lean.IR.findEnvDecl (← Lean.getEnv) ``nextWorker
    | throwError "missing compiled nextWorker"
  Lean.logInfo m!"compiled {decl.name}"

example (i : Nat) : nextWorker 4 i < 4 := nextWorker_lt 4 i (by decide)
#guard (List.range 4).map (nextWorker 4) == [1, 2, 3, 0]
#eval nextWorker 1 0
#eval nextWorker 8 3
