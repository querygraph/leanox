module
public import Registry

initialize do
  recordPlugin "broken"
  throw (IO.userError "plugin rejected")
