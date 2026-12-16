module
public import Init

public initialize pluginState : IO.Ref Nat ← IO.mkRef 0

public def recordPlugin (name : String) : IO Unit :=
  IO.FS.withFile "events" .append fun h => h.putStrLn name
