module
public import Registry

initialize do
  -- The lock owner can suspend while other callers are waiting to enter.
  let child ← IO.asTask (IO.sleep 5)
  IO.ofExcept (← IO.wait child)
  pluginState.modify (· + 1)
  recordPlugin "inner"
