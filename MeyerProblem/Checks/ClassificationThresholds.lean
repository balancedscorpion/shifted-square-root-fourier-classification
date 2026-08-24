import Mathlib.Util.AssertNoSorry
import MeyerProblem.Classification.Thresholds

/-!
# Classification-threshold regression checks
-/

namespace MeyerProblem.Checks

open MeyerProblem.Classification

example : 0 ≤ Modular.cuspHalfOrder (1 / 2) (1 / 8) :=
  (even_cuspHalfOrder_nonneg_iff (1 / 8)).2 (by norm_num)

example : 0 ≤ Modular.cuspHalfOrder (3 / 2) (3 / 8) :=
  (odd_cuspHalfOrder_nonneg_iff (3 / 8)).2 (by norm_num)

example : Complex.I * FourierEigenvalue.negI.value = 1 :=
  odd_w4_sign_of_fourier_negI

example : Complex.I * FourierEigenvalue.I.value = -1 :=
  odd_w4_sign_of_fourier_I

assert_no_sorry MeyerProblem.Classification.even_cuspHalfOrder_nonneg_iff
assert_no_sorry MeyerProblem.Classification.even_cuspHalfOrder_neg_iff
assert_no_sorry MeyerProblem.Classification.odd_cuspHalfOrder_nonneg_iff
assert_no_sorry MeyerProblem.Classification.odd_cuspHalfOrder_neg_iff
assert_no_sorry MeyerProblem.Classification.even_w4_sign_of_fourier_one
assert_no_sorry MeyerProblem.Classification.even_w4_sign_of_fourier_negOne
assert_no_sorry MeyerProblem.Classification.odd_w4_sign_of_fourier_I
assert_no_sorry MeyerProblem.Classification.odd_w4_sign_of_fourier_negI

end MeyerProblem.Checks
