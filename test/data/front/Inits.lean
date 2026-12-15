initialize counter : IO.Ref Nat ← IO.mkRef 42
initialize greeting : String ← pure "hello from an initializer"
initialize IO.println "unit initializers run as well"

def readCounter : IO Nat := counter.get
