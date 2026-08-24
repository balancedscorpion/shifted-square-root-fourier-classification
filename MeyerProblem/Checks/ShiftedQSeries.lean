import MeyerProblem.Series.ShiftedQSeries
import Mathlib.Util.AssertNoSorry

/-!
# Shifted q-series regression checks
-/

namespace MeyerProblem.Checks

noncomputable section

open MeyerProblem.ShiftedQSeries
open Filter Set

example (a : PolynomialGrowthSequence) {theta : ℝ} (htheta : 0 ≤ theta)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ UpperHalfPlane.upperHalfPlaneSet) :
    TendstoUniformlyOn
      (fun N : ℕ ↦ fun z : ℂ ↦ ∑ n ∈ Finset.range N, term a theta n z)
      (sum a theta) atTop K :=
  shiftedQSeries_normalConvergence a.growth htheta hK hKU

example (a : PolynomialGrowthSequence) (theta : ℝ) (z : ℂ) :
    sum a theta z =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * theta * z) * sum a 0 z :=
  sum_eq_shift_factor_mul a theta z

example (a : PolynomialGrowthSequence) {theta : ℝ} (htheta : 0 ≤ theta) :
    DifferentiableOn ℂ (sum a theta) UpperHalfPlane.upperHalfPlaneSet :=
  differentiableOn_sum a.growth htheta

example (a : PolynomialGrowthSequence) (theta : ℝ) (z : ℂ) :
    sum a theta (z + 1) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * theta) * sum a theta z :=
  sum_add_one a theta z

example (a : PolynomialGrowthSequence) (n : ℕ) :
    (a : ℕ → ℂ) n =
      (UpperHalfPlane.qExpansion 1 (onUpperHalfPlane a 0)).coeff n :=
  qExpansion_coeff_unshifted a n

example (theta : ℝ) :
    Function.Injective
      (fun a : PolynomialGrowthSequence ↦ onUpperHalfPlane a theta) :=
  onUpperHalfPlane_injective theta

assert_no_sorry MeyerProblem.ShiftedQSeries.summable_term
assert_no_sorry MeyerProblem.ShiftedQSeries.exists_uniform_majorant
assert_no_sorry MeyerProblem.ShiftedQSeries.exists_uniform_majorant_on_compact
assert_no_sorry MeyerProblem.ShiftedQSeries.shiftedQSeries_normalConvergence
assert_no_sorry MeyerProblem.ShiftedQSeries.differentiableOn_sum
assert_no_sorry MeyerProblem.ShiftedQSeries.hasDerivAt_sum
assert_no_sorry MeyerProblem.ShiftedQSeries.sum_coeff_add
assert_no_sorry MeyerProblem.ShiftedQSeries.sum_coeff_smul
assert_no_sorry MeyerProblem.ShiftedQSeries.sum_add_one
assert_no_sorry MeyerProblem.ShiftedQSeries.sum_eq_shift_factor_mul
assert_no_sorry MeyerProblem.ShiftedQSeries.analyticAt_cuspFunction_zero
assert_no_sorry MeyerProblem.ShiftedQSeries.qExpansion_coeff_unshifted
assert_no_sorry MeyerProblem.ShiftedQSeries.onUpperHalfPlane_injective

end

end MeyerProblem.Checks
