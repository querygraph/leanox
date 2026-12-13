/- Check the induction rule and both computation rules for a unary
   datatype. The congruence proof uses only equality elimination. -/
inductive Steps where
  | done
  | more (rest : Steps)

noncomputable def copySteps (s : Steps) : Steps :=
  @Steps.rec.{1} (fun _ => Steps) Steps.done
    (fun _ result => Steps.more result) s

theorem copyDone : copySteps Steps.done = Steps.done := rfl

theorem copyMore (s : Steps) : copySteps (Steps.more s) = Steps.more (copySteps s) :=
  by rfl

theorem moreCongr (a b : Steps) (h : a = b) : Steps.more a = Steps.more b :=
  @Eq.rec.{0,1} Steps a (fun x _ => Steps.more a = Steps.more x)
    rfl b h

theorem copyIdentity (s : Steps) : copySteps s = s :=
  @Steps.rec.{0} (fun x => copySteps x = x) copyDone
    (fun x ih => moreCongr (copySteps x) x ih) s
