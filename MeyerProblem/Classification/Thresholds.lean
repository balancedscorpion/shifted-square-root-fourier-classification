import MeyerProblem.LinearAlgebra.FourierOrderFour
import MeyerProblem.Modular.CuspHalf

/-!
# Classification thresholds and sign locks

This file isolates the small but convention-sensitive arithmetic used by the final sector
classification.  It makes the endpoint inequalities and the odd `-i` sign theorem-level facts,
rather than leaving them to incidental simplifier behavior.
-/

namespace MeyerProblem

noncomputable section

namespace Classification

/-- At weight `1 / 2`, nonnegative half-cusp order is exactly the even threshold
`theta ≤ 1 / 8`. -/
theorem even_cuspHalfOrder_nonneg_iff (theta : ℝ) :
    0 ≤ Modular.cuspHalfOrder (1 / 2) theta ↔ theta ≤ 1 / 8 := by
  simp only [Modular.cuspHalfOrder]
  constructor <;> intro h <;> norm_num at h ⊢ <;> linarith

/-- The complementary strict form of the even threshold. -/
theorem even_cuspHalfOrder_neg_iff (theta : ℝ) :
    Modular.cuspHalfOrder (1 / 2) theta < 0 ↔ 1 / 8 < theta := by
  simp only [Modular.cuspHalfOrder]
  constructor <;> intro h <;> norm_num at h ⊢ <;> linarith

/-- At weight `3 / 2`, nonnegative half-cusp order is exactly the odd threshold
`theta ≤ 3 / 8`. -/
theorem odd_cuspHalfOrder_nonneg_iff (theta : ℝ) :
    0 ≤ Modular.cuspHalfOrder (3 / 2) theta ↔ theta ≤ 3 / 8 := by
  simp only [Modular.cuspHalfOrder]
  constructor <;> intro h <;> norm_num at h ⊢ <;> linarith

/-- The complementary strict form of the odd threshold. -/
theorem odd_cuspHalfOrder_neg_iff (theta : ℝ) :
    Modular.cuspHalfOrder (3 / 2) theta < 0 ↔ 3 / 8 < theta := by
  simp only [Modular.cuspHalfOrder]
  constructor <;> intro h <;> norm_num at h ⊢ <;> linarith

/-- The even `+1` Fourier sector has positive Fricke sign. -/
@[simp]
theorem even_w4_sign_of_fourier_one : FourierEigenvalue.one.value = 1 :=
  rfl

/-- The even `-1` Fourier sector has negative Fricke sign. -/
@[simp]
theorem even_w4_sign_of_fourier_negOne : FourierEigenvalue.negOne.value = -1 :=
  rfl

/-- The `+i` Fourier sector has negative sign in the odd Gaussian correspondence. -/
@[simp]
theorem odd_w4_sign_of_fourier_I :
    Complex.I * FourierEigenvalue.I.value = -1 := by
  simp

/-- The `-i` Fourier sector has positive sign in the odd Gaussian correspondence. -/
@[simp]
theorem odd_w4_sign_of_fourier_negI :
    Complex.I * FourierEigenvalue.negI.value = 1 := by
  simp

end Classification

end

end MeyerProblem
