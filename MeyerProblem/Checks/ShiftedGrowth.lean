import MeyerProblem.Atomic.ShiftedGrowth
import Mathlib.Util.AssertNoSorry

/-!
# Shifted-growth regression checks
-/

namespace MeyerProblem.Checks

example {a : ℕ → ℂ} (ha : PolynomialGrowth a) :
    PolynomialGrowth (fun n => a n * (shiftedRadius (1 / 8 : ℝ) n : ℂ)) :=
  ha.mul_shiftedRadius (by norm_num)

example {a : ℕ → ℂ} (ha : PolynomialGrowth a) :
    PolynomialGrowth (fun n => a n / (shiftedRadius (3 / 8 : ℝ) n : ℂ)) :=
  ha.div_shiftedRadius (by norm_num)

assert_no_sorry MeyerProblem.polynomialGrowth_shiftedRadius
assert_no_sorry MeyerProblem.polynomialGrowth_inv_shiftedRadius
assert_no_sorry MeyerProblem.PolynomialGrowth.mul_shiftedRadius
assert_no_sorry MeyerProblem.PolynomialGrowth.div_shiftedRadius

end MeyerProblem.Checks
