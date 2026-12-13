prelude
import Init.Prelude
structure Sample where
  state : Nat
  weight : Nat
class Bump (α : Type) where
  bump : α → α
instance bumpNat : Bump Nat where
  bump := Nat.succ
