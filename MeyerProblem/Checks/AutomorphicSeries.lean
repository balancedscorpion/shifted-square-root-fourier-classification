import MeyerProblem.Series.AutomorphicSeries
import Mathlib.Util.AssertNoSorry

/-!
# Automorphic-series regression checks
-/

namespace MeyerProblem.Checks

noncomputable section

open MeyerProblem.AutomorphicSeries

example (z : UpperHalfPlane) : W4 (W4 z) = z := by
  simp

example (z : UpperHalfPlane) (kappa : ℝ) :
    rightHalfPower (upperToRightHalfPlane (W4 z)) kappa *
      rightHalfPower (upperToRightHalfPlane z) kappa = 1 := by
  exact rightHalfPower_W4_mul z kappa

example {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) :
    toFun f (W4 z) =
      epsilon * rightHalfPower (upperToRightHalfPlane z) kappa * toFun f z := by
  exact fricke f z

example {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) :
    toFun f ((1 : ℝ) +ᵥ z) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * theta) * toFun f z := by
  exact translate_one f z

example {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) :
    DifferentiableOn ℂ (toComplexFun f) UpperHalfPlane.upperHalfPlaneSet :=
  differentiableOn_toComplexFun f

example {kappa theta : ℝ} {epsilon c : ℂ}
    (f g : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) :
    toFun (c • f + g) z = c * toFun f z + toFun g z := by
  rw [toFun_add, toFun_smul]

example {kappa theta : ℝ} {epsilon : ℂ} :
    Function.Injective
      (toFun : AutomorphicSeries kappa theta epsilon → UpperHalfPlane → ℂ) :=
  toFun_injective

example {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) :
    epsilon ^ 2 = 1 :=
  epsilon_sq_eq_one_of_ne_zero f hf

assert_no_sorry MeyerProblem.W4
assert_no_sorry MeyerProblem.W4_involutive
assert_no_sorry MeyerProblem.upperToRightHalfPlane_W4
assert_no_sorry MeyerProblem.rightHalfPower_inv_mul
assert_no_sorry MeyerProblem.rightHalfPower_W4_mul
assert_no_sorry MeyerProblem.ShiftedQSeries.summable_term_real
assert_no_sorry MeyerProblem.ShiftedQSeries.differentiableOn_sum_real
assert_no_sorry MeyerProblem.automorphicSeriesSubmodule
assert_no_sorry MeyerProblem.AutomorphicSeries.fricke
assert_no_sorry MeyerProblem.AutomorphicSeries.translate_one
assert_no_sorry MeyerProblem.AutomorphicSeries.differentiableOn_toComplexFun
assert_no_sorry MeyerProblem.AutomorphicSeries.ext
assert_no_sorry MeyerProblem.AutomorphicSeries.coeffLinearMap
assert_no_sorry MeyerProblem.AutomorphicSeries.toFunLinearMap
assert_no_sorry MeyerProblem.AutomorphicSeries.toFun_injective
assert_no_sorry MeyerProblem.AutomorphicSeries.fricke_twice
assert_no_sorry MeyerProblem.AutomorphicSeries.epsilon_square_consistency
assert_no_sorry MeyerProblem.AutomorphicSeries.epsilon_sq_eq_one_of_ne_zero

end

end MeyerProblem.Checks
