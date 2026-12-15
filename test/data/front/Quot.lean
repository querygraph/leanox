prelude
universe u v
inductive Eq : {α : Sort u} → α → α → Prop where
  | refl (a : α) : Eq a a
init_quot
set_option pp.all true
#check @Quot.lift
#check @Quot.ind
#print Quot.mk
#print Quot

/-- Quot.lift reduces on Quot.mk in the kernel. -/
theorem lift_mk {α : Sort u} {β : Sort v} (r : α → α → Prop) (f : α → β)
    (h : ∀ a b, r a b → Eq (f a) (f b)) (a : α) :
    Eq (Quot.lift f h (Quot.mk r a)) (f a) := Eq.refl (f a)

theorem ind_mk {α : Sort u} (r : α → α → Prop) (β : Quot r → Prop)
    (mk : ∀ a, β (Quot.mk r a)) (q : Quot r) : β q := Quot.ind mk q
