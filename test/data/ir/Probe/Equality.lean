module

public import Lean.Expr

open Lean

-- Each side shares its own subtrees. A rename changes structural
-- equality while leaving the alpha-equivalence test unchanged.
@[noinline] private def tree (n : Nat) (x : Name) (bi : BinderInfo) : Expr :=
  let t := mkLambda x bi (mkConst `T [.param `u]) (mkApp (.bvar 0) (mkNatLit n))
  (List.range (12 + n % 4)).foldl (fun e _ => mkApp e e) t

public def expressionEquality (n : Nat) : String :=
  let a := tree n `x .default
  let b := tree n `y .implicit
  let mark (i : Nat) (e : Expr) := Expr.mdata (KVMap.empty.insert `origin (.ofNat i)) e
  let terms := [a, tree n `x .default, b, tree (n+1) `x .default,
    mark n a, mark n b, mark (n+1) a, mkProj `S 0 a, mkProj `S 1 b,
    Expr.letE `x a a (.bvar 0) true, Expr.letE `y b b (.bvar 0) false]
  toString <| terms.flatMap fun x => terms.map fun y =>
    (x == y, x.equal y, x.lt y, x.quickLt y)
