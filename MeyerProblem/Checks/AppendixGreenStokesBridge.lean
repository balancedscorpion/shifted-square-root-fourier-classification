import MeyerProblem.Appendix.GreenStokesBridge
import Mathlib.Util.AssertNoSorry

/-! Regression checks for the proved local residue, homotopy, and cusp-boundary bridges. -/

namespace MeyerProblem.Checks.AppendixGreenStokesBridge

open Complex Metric Set
open scoped ENat Real unitInterval

open MeyerProblem.Appendix

#check logarithmicDerivativeForm
#check logarithmicDerivativeFormDeriv_symm
#check curveIntegral_logarithmicDerivative_homotopy
#check logDeriv_thetaComplexRescaledFun_add_two
#check curveIntegral_logarithmicDerivativeForm_theta_paired_segments_cancel
#check curveIntegral_positiveCirclePath_eq_circleIntegral
#check curveIntegral_logarithmicDerivativeForm_comp_qParam_two_horizontal
#check exists_puncturedClosedBall_ne_zero_of_analyticOrder
#check exists_curveIntegral_logarithmicDerivativeForm_positiveCirclePath_eq_analyticOrder
#check analyticOrderAt_thetaInfinityCuspFunction_eq_firstNonzeroIndex
#check exists_curveIntegral_thetaInfinityCuspFunction_horizontal_eq_firstNonzeroIndex
#check thetaComplexRescaledFun_eq_exp_mul_infinityCuspFunction
#check logDeriv_thetaComplexRescaledFun_eq_infinityCuspFunction

example {F : ℂ → ℂ} {c : ℂ} {m : ℕ}
    (hF : AnalyticAt ℂ F c) (horder : analyticOrderAt F c = m) :
    ∃ R > 0, ∀ r, 0 < r → r ≤ R →
      (∮ z in C(c, r), logDeriv F z) =
        2 * Real.pi * Complex.I * (m : ℂ) :=
  exists_circleIntegral_logDeriv_eq_analyticOrder hF horder

example {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (z : UpperHalfPlane) :
    ∃ R > 0, ∀ r, 0 < r → r ≤ R →
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
          (∮ w in C((z : ℂ), r), logDeriv (thetaComplexRescaledFun f) w) =
        (thetaInteriorOrder f hf z : ℂ) :=
  exists_normalizedCircleIntegral_logDeriv_theta_eq_interiorOrder f hf z

example {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) :
    ∃ R > 0, ∀ Y, 0 < Y → thetaInfinityQRadius Y ≤ R →
      (∫ᶜ z in thetaInfinityHorizontalPath Y,
        logarithmicDerivativeForm
          (UpperHalfPlane.cuspFunction 2 (thetaInfinityPeriodicPart f) ∘
            Function.Periodic.qParam 2) z) =
        2 * Real.pi * Complex.I * (firstNonzeroIndex f hf : ℂ) :=
  exists_curveIntegral_thetaInfinityCuspFunction_horizontal_eq_firstNonzeroIndex f hf

example {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (P : Finset UpperHalfPlane) :
    ∃ R : UpperHalfPlane → ℝ,
      (∀ z ∈ P, 0 < R z) ∧
      ∀ r : UpperHalfPlane → ℝ,
        (∀ z ∈ P, 0 < r z ∧ r z ≤ R z) →
        ∑ z ∈ P, (2 * Real.pi * Complex.I : ℂ)⁻¹ *
            (∮ w in C((z : ℂ), r z), logDeriv (thetaComplexRescaledFun f) w) =
          (thetaFinitePunctureMass f hf P : ℂ) :=
  exists_radii_normalizedCircleIntegral_logDeriv_theta_sum_eq f hf P

assert_no_sorry MeyerProblem.Appendix.exists_circleIntegral_logDeriv_eq_analyticOrder
assert_no_sorry MeyerProblem.Appendix.logarithmicDerivativeFormDeriv_symm
assert_no_sorry MeyerProblem.Appendix.curveIntegral_logarithmicDerivative_homotopy
assert_no_sorry MeyerProblem.Appendix.logDeriv_thetaComplexRescaledFun_add_two
assert_no_sorry MeyerProblem.Appendix.curveIntegral_logarithmicDerivativeForm_theta_segment_add_two
assert_no_sorry MeyerProblem.Appendix.curveIntegral_logarithmicDerivativeForm_theta_paired_segments_cancel
assert_no_sorry MeyerProblem.Appendix.curveIntegral_positiveCirclePath_eq_circleIntegral
assert_no_sorry MeyerProblem.Appendix.qParam_two_lineMap_eq_circleMap
assert_no_sorry MeyerProblem.Appendix.curveIntegral_logarithmicDerivativeForm_comp_qParam_two_horizontal
assert_no_sorry MeyerProblem.Appendix.exists_puncturedClosedBall_ne_zero_of_analyticOrder
assert_no_sorry MeyerProblem.Appendix.exists_curveIntegral_logarithmicDerivativeForm_positiveCirclePath_eq_analyticOrder
assert_no_sorry MeyerProblem.Appendix.exists_curveIntegral_logarithmicDerivativeForm_comp_qParam_two_horizontal_eq_analyticOrder
assert_no_sorry MeyerProblem.Appendix.analyticOrderAt_cuspFunction_eq_qExpansion_order
assert_no_sorry MeyerProblem.Appendix.analyticOrderAt_thetaInfinityCuspFunction_eq_firstNonzeroIndex
assert_no_sorry MeyerProblem.Appendix.exists_curveIntegral_thetaInfinityCuspFunction_horizontal_eq_firstNonzeroIndex
assert_no_sorry MeyerProblem.Appendix.thetaComplexRescaledFun_eq_exp_mul_infinityCuspFunction
assert_no_sorry MeyerProblem.Appendix.logDeriv_thetaComplexRescaledFun_eq_infinityCuspFunction
assert_no_sorry MeyerProblem.Appendix.exists_circleIntegral_logDeriv_theta_eq_interiorOrder
assert_no_sorry MeyerProblem.Appendix.exists_curveIntegral_logarithmicDerivativeForm_theta_positiveCirclePath_eq_interiorOrder
assert_no_sorry MeyerProblem.Appendix.exists_normalizedCircleIntegral_logDeriv_theta_eq_interiorOrder
assert_no_sorry MeyerProblem.Appendix.thetaFinitePunctureMass
assert_no_sorry MeyerProblem.Appendix.exists_radii_normalizedCircleIntegral_logDeriv_theta_sum_eq

end MeyerProblem.Checks.AppendixGreenStokesBridge
