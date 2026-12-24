/- Writes test/data/Layout5.olean, a small module in Lean 4.38's file
   layout: the flags of inductive types, a numeral of more than 63 bits,
   and proofs by reflexivity and eta. It imports nothing.
   ELAN_TOOLCHAIN=leanprover/lean4:v4.38.0-rc1 lean --run layout5.lean OUT.olean -/
import Lean
open Lean

def type : Expr := .sort 1
def cnst (n : Name) : Expr := .const n []
def arrow (a b : Expr) : Expr := .forallE `a a b .default

def inductiveDecl (name : Name) (ty : Expr) (ctors : List Constructor)
    (proj eta : Bool) (nparams := 0) : Declaration :=
  .inductDecl [] nparams [{
    name, ctors
    type := ty
    isImpredicative := false
    isK := false
    hasProjections := proj
    hasEta := eta
    hasLargeElim := true }] false

def eqTy (n : Name) (a b : Expr) : Expr := mkApp2 (.app (cnst `Eq) (cnst n)) a b
def refl (n : Name) (a : Expr) : Expr := mkApp2 (cnst `Eq.refl) (cnst n) a
def thm (name : Name) (type value : Expr) : Declaration :=
  .thmDecl { name, levelParams := [], type, value }
def big : Nat := 2^70 + 3

def decls : List Declaration := [
  inductiveDecl `Nat type [⟨`Nat.zero, cnst `Nat⟩, ⟨`Nat.succ, arrow (cnst `Nat) (cnst `Nat)⟩] false false,
  .inductDecl [] 2 [{
    name := `Eq
    type := .forallE `α type (arrow (.bvar 0) (arrow (.bvar 1) (.sort 0))) .default
    ctors := [⟨`Eq.refl, .forallE `α type (.forallE `a (.bvar 0)
      (mkApp3 (cnst `Eq) (.bvar 1) (.bvar 0) (.bvar 0)) .default) .default⟩]
    isImpredicative := false
    isK := true
    hasProjections := false
    hasEta := false
    hasLargeElim := true }] false,
  inductiveDecl `Pair type [⟨`Pair.mk, arrow (cnst `Nat) (arrow (cnst `Nat) (cnst `Pair))⟩] true true,
  inductiveDecl `Plain type [⟨`Plain.mk, arrow (cnst `Nat) (cnst `Plain)⟩] true false,
  inductiveDecl `Tree type [⟨`Tree.leaf, cnst `Tree⟩,
    ⟨`Tree.node, arrow (arrow (cnst `Nat) (cnst `Tree)) (cnst `Tree)⟩] false false,
  .defnDecl {
    name := `big
    levelParams := []
    type := cnst `Nat
    value := .lit (.natVal big)
    hints := .abbrev
    safety := .safe },
  thm `bigEq (eqTy `Nat (cnst `big) (.lit (.natVal big))) (refl `Nat (cnst `big)),
  thm `pairEta (.forallE `p (cnst `Pair) (eqTy `Pair (.bvar 0)
      (mkApp2 (cnst `Pair.mk) (.proj `Pair 0 (.bvar 0)) (.proj `Pair 1 (.bvar 0)))) .default)
    (.lam `p (cnst `Pair) (refl `Pair (.bvar 0)) .default)]

def main (args : List String) : IO Unit := do
  let mut env ← mkEmptyEnvironment
  env := env.setMainModule `Layout5
  for d in decls do
    match env.addDeclCore 0 0 d none with
    | .ok e => env := e
    | .error e => throw <| IO.userError (← (e.toMessageData {}).toString)
  writeModule env args[0]!
