import Mathlib.Basic.Complex.Basic

namespace ComplexClient

-- Exercise a complex identity through the field instance, then a real
-- polynomial identity through the coordinate projections.
theorem twoQuarterTurns (z : ℂ) : Complex.I * (Complex.I * z) = -z := by
  rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]

theorem squaredLength_mul (z w : ℂ) :
    (z * w).re ^ 2 + (z * w).im ^ 2 =
      (z.re ^ 2 + z.im ^ 2) * (w.re ^ 2 + w.im ^ 2) := by
  rw [Complex.mul_re, Complex.mul_im]
  ring

#print axioms twoQuarterTurns
#print axioms squaredLength_mul

end ComplexClient
