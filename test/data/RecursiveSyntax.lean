import Lean.Elab.Command

open Lean

-- The elaborator normally simplifies these expressions. Send them
-- directly to Lean's kernel so the .olean records its actual choices.
run_cmd Elab.Command.liftCoreM do
  let univ := mkSort 1
  let field := fun (ty result : Expr) => Expr.forallE `arg ty result .default
  let hide := fun (ty arg : Expr) => mkApp (.lam `ignored univ ty .default) arg
  -- Recursive in the syntax, though the field reduces to Nat.
  let tree := mkConst `ErasedTree
  addDecl <| .inductDecl [] 0 [{
    name := `ErasedTree, type := univ, ctors := [
      { name := `ErasedTree.mk, type := field (hide (mkConst ``Nat) tree) tree }
    ] }] false
  -- The two Option arguments reduce to the same type. Lean makes
  -- separate auxiliary recursors for the two original expressions.
  let branch := mkConst `SyntaxBranch
  let opt := fun ty => mkApp (mkConst ``Option [0]) ty
  addDecl <| .inductDecl [] 0 [{
    name := `SyntaxBranch, type := univ, ctors := [
      { name := `SyntaxBranch.left, type := field (opt (hide branch (mkConst ``Nat))) branch },
      { name := `SyntaxBranch.right, type := field (opt branch) branch }
    ] }] false
  let .inductInfo tree ← getConstInfo `ErasedTree | throwError "missing ErasedTree"
  let .inductInfo branch ← getConstInfo `SyntaxBranch | throwError "missing SyntaxBranch"
  unless tree.isRec && branch.numNested == 2 do
    throwError "unexpected recursive or nested metadata"
