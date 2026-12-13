/- A small part of the scheduler contract provable using only the native
   parser, elaborator and kernel. A pair of successful checks is encoded
   by its eliminator so the proof needs no imported logic library. -/

def Both (P Q : Prop) : Prop := ∀ R : Prop, (P → Q → R) → R

theorem reorder (P Q : Prop) : Both P Q → Both Q P := by
  intro done R combine
  exact done R (fun p q => combine q p)

theorem splitLeft (P Q : Prop) (done : Both P Q) : P :=
  done P (fun p _q => p)

theorem splitRight (P Q : Prop) (done : Both P Q) : Q :=
  done Q (fun _p q => q)

theorem merge (P Q : Prop) (p : P) (q : Q) : Both P Q :=
  fun _R combine => combine p q

theorem regroup (P Q R : Prop) (done : Both P (Both Q R)) : Both (Both P Q) R :=
  done (Both (Both P Q) R)
    (fun p qr => qr (Both (Both P Q) R)
      (fun q r => merge (Both P Q) R (merge P Q p q) r))
