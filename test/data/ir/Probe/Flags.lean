module
import all Lean.Compiler.FFI

open Lean.Compiler.FFI

-- Exercise the raw strings as well as the public path substitution.
-- A root containing a space must remain one argument after substitution.
public def compilerFlags (n : Nat) : String :=
  let root : System.FilePath := s!"/path with spaces/toolchain-{n}"
  let static := n % 2 == 0
  reprStr (getLeancExtraFlags (), getLeancInternalFlags (),
    getBuiltinLinkerFlags static, getBuiltinInternalLinkerFlags (),
    getCFlags root, getInternalCFlags root, getLinkerFlags root static,
    getInternalLinkerFlags root)
