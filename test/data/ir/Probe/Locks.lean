module
public import Std.Sync.Mutex
public import Std.Sync.RecursiveMutex
public import Std.Sync.SharedMutex

-- More contenders than workers. Each repeatedly releases and retakes
-- the same mutex. Increasing n changes the work per task.
public def contended (n : Nat) : IO String := do
  let total ← Std.Mutex.new 0
  let adders ← (List.range 96).mapM fun i => IO.asTask do
    for _ in [0:n] do
      total.atomically (modify (· + i))
  for t in adders do IO.ofExcept (← IO.wait t)
  return toString (← total.atomically get)

public def lockKinds (n : Nat) : IO String := do
  let mutex ← Std.BaseMutex.new
  let acquired ← mutex.tryLock
  if acquired then mutex.unlock

  let recursive ← Std.BaseRecursiveMutex.new
  recursive.lock
  let again ← recursive.tryLock
  if again then recursive.unlock
  recursive.unlock

  let shared ← Std.BaseSharedMutex.new
  let reading ← shared.tryRead
  if reading then shared.unlockRead
  let writing ← shared.tryWrite
  if writing then shared.unlockWrite

  -- A waiting task may observe the flag before or after notifyOne.
  let cv ← Std.Condvar.new
  let gate ← Std.Mutex.new false
  let waiter ← IO.asTask do
    gate.atomicallyOnce cv get (pure ())
    shared.read
    shared.unlockRead
    return n
  shared.write
  gate.atomically (set true)
  cv.notifyOne
  shared.unlockWrite
  let result ← IO.ofExcept (← IO.wait waiter)
  return s!"{acquired} {again} {reading} {writing} {result}"
