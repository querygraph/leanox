module
public import Lean.Cadical.Basic
public import Lean.Cadical.Internal

open Lean.Cadical.Internal

local instance : ToString Status := ⟨fun r => toString r.toInt32⟩

/-- Independent solvers, signed words and incremental assumptions. -/
public def cadical (n : Nat) : IO String := do
  let s ← Solver.new
  let x := (n + 1).toInt32
  let y := x + 1
  let setup := s!"{signature} {← s.state} {← s.status} {Solver.isValidOption "seed"} {Solver.isPreprocessingOption "elim"} {Solver.isValidLongOption "--quiet"} {Solver.isValidConfiguration "sat"}"
  let options := s!"{← s.configure "sat"} {← s.setLongOption "--quiet"} {← s.set "seed" x} {← s.get "seed"} {← s.set "unknown" 0} {← s.isValidLimit "conflicts"} {← s.limit "conflicts" 200}"
  s.optimize 0
  s.resize (y + 1)
  s.freeze x
  s.phase (-x)
  s.unphase x
  let vars := s!"{← s.vars} {← s.frozen (-x)} {← s.frozen y}"
  s.melt x
  s.add (-x)
  let adding ← s.state
  s.add 0
  s.clause #[x, y]
  s.assume x
  s.resetAssumptions
  let task ← BaseIO.asTask s.solve .dedicated
  let result := task.get
  let model := s!"{result} {← s.state} {← s.status} {← s.val x} {← s.val y} {← s.fixed x} {← s.flippable x} {← s.flip x}"
  let stats := s!"{← s.active} {← s.redundant} {← s.irredundant} {← s.inconsistent}"
  s.assume x
  let conflict := s!"{← s.solve} {← s.state} {← s.failed x} {← s.inconsistent}"
  s.conclude
  s.constrain (-y)
  s.constrain 0
  let restricted := s!"{← s.solve} {← s.constraintFailed}"
  s.resetConstraint
  let resumed := s!"{← s.simplify 1} {← s.solve} {← s.val (-x)}"
  s.clause #[]
  let finalState := s!"{← s.solve} {← s.inconsistent}"
  return s!"{setup} {options} {vars} {adding} {model} {stats} {conflict} {restricted} {resumed} {finalState}"

/-- Wait until a pigeonhole search is running, interrupt it, then
    reuse the solver. The harness bounds the wait from outside. -/
public def cadicalCancel (holes : Nat) : IO String := do
  let s ← Solver.new
  let var := fun p h : Nat => (p * holes + h + 1).toInt32
  for p in [:holes + 1] do
    for h in [:holes] do
      s.add (var p h)
    s.add 0
  for h in [:holes] do
    for p in [:holes + 1] do
      for q in [:p] do
        s.clause #[-var p h, -var q h]
  let task ← BaseIO.asTask s.solve .dedicated
  while (← s.state) != 16 do
    if (← IO.getTaskState task) == .finished then return "already finished"
    IO.sleep 1
  s.terminate
  let interrupted := task.get
  s.clause #[]
  return s!"{interrupted} {← s.solve}"

/-- Lean 4.37 solveWithTerminator: the callback stops a pigeonhole search
    on its fourth poll, then the solver is reused. -/
public def cadicalStop (holes : Nat) : IO String := do
  let s ← Solver.new
  let var := fun p h : Nat => (p * holes + h + 1).toInt32
  for p in [:holes + 1] do
    for h in [:holes] do
      s.add (var p h)
    s.add 0
  for h in [:holes] do
    for p in [:holes + 1] do
      for q in [:p] do
        s.clause #[-var p h, -var q h]
  let polls ← IO.mkRef 0
  let stopped ← s.solveWithTerminator do
    polls.modify (· + 1)
    return (← polls.get) ≥ 4
  let asked : Bool := (← polls.get) ≥ 4
  s.clause #[]
  return s!"{stopped} {asked} {← s.solve}"

/-- Exercise LeanOx's API guards. Never invoke these invalid calls in Lean. -/
public def cadicalInvalid (n : Nat) : IO String := do
  let s ← Solver.new
  match n with
  | 0 => s.assume 0
  | 1 => s.add Int32.minValue
  | 2 => s.melt 1
  | 3 => discard s.solve; s.add 1; discard s.solve
  | _ => discard (s.val 1)
  return "invalid call accepted"

/-- LeanOx-only probe. A worker hits a runtime guard before it can
resolve the promise that the caller is waiting on. -/
public def taskGuard (n : Nat) : IO String := do
  let p ← IO.Promise.new
  let _ ← IO.asTask do p.resolve (← cadicalInvalid n)
  return p.result!.get
