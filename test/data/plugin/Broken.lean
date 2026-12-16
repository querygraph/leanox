module
public import Registry

initialize do
  recordPlugin "broken"
  throw (IO.userError "plugin rejected")

-- The first failure must stop this module, even when loaded again.
initialize do
  recordPlugin "continued after failure"
