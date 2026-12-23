import Lean
/-! Statements that stock Lean's kernel accepts and an earlier LeanOx
refused or took half a minute over. The first group is after slean's
closed_variables test and the second its fast_kernel_many_arguments. -/
open Lean

noncomputable section
def R (_ _ : Unit) : Prop := False
theorem Q : Acc R () := Acc.intro () (fun _ h => False.elim h)
structure S where
  a : Nat
  b : Nat
def s (p : Acc R ()) : S := ⟨Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 2) p, 0⟩
end

/-! `(s p).a = (s Q).a`: the two proofs are equal, so the two recursions
are, as long as neither kernel looks into the theorem `Q`. -/
run_meta do
  let nat := mkConst ``Nat
  let field (p : Expr) := Expr.proj ``S 0 (mkApp (mkConst ``s) p)
  let acc ← Meta.inferType (mkConst ``Q)
  addDecl (.thmDecl {
    name := `proofs_do_not_reduce, levelParams := []
    type := mkForall `p .default acc (mkApp3 (mkConst ``Eq [1]) nat (field (.bvar 0)) (field (mkConst ``Q)))
    value := mkLambda `p .default acc (mkApp2 (mkConst ``Eq.refl [1]) nat (field (.bvar 0))) })

/-! A function that takes its arguments one at a time, each application
made twice with different last arguments. -/
def Arity : Nat → Type
  | 0 => Nat
  | n + 1 => Nat → Arity n
axiom F : (n : Nat) → Arity n
inductive P {α : Type} : α → Prop
  | intro (x : α) : P x
def go : (n : Nat) → Arity n → List Prop
  | 0, _ => []
  | n + 1, f => P (f 1) :: go n (f 0)
def len : List Prop → Nat
  | [] => 0
  | _ :: l => len l + 1
theorem many_arguments : len (go 60000 (F 60000)) = 60000 := by decide +kernel
