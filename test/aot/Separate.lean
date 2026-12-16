module
@[noinline] private def more (n : Nat) := n + 2
public def independent (n : Nat) := more n

@[export leanox_optional_export] public def provide (n : Nat) := n + 5
