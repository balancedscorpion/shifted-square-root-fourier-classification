import MeyerProblem.Appendix.Valence
import Mathlib.Util.AssertNoSorry

/-!
# Independent theta-group valence regression checks
-/

namespace MeyerProblem.Checks.AppendixValence

open MeyerProblem.Appendix

example (theta : ℝ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * theta)‖ = 1 :=
  norm_thetaTranslationMultiplier theta

example {kappa theta : ℝ} (f : AutomorphicSeries kappa theta (-1 : ℂ)) :
    thetaRescaledFun f UpperHalfPlane.I = 0 :=
  thetaRescaledFun_I_eq_zero_of_negative f

example {theta cuspOne ellipticOrder otherOrders : ℝ} {m : ℕ}
    (hval : ThetaValenceEquality (1 / 2) theta m cuspOne ellipticOrder otherOrders)
    (hcusp : 0 ≤ cuspOne) (helliptic : 0 ≤ ellipticOrder)
    (hother : 0 ≤ otherOrders) :
    theta ≤ 1 / 8 :=
  theta_le_one_eighth_of_valence hval hcusp helliptic hother

example {theta cuspOne ellipticOrder otherOrders : ℝ} {m : ℕ}
    (htheta : 0 < theta)
    (hval : ThetaValenceEquality (3 / 2) theta m cuspOne ellipticOrder otherOrders)
    (hcusp : 0 ≤ cuspOne) (helliptic : 1 ≤ ellipticOrder)
    (hother : 0 ≤ otherOrders) : False :=
  no_negative_sign_valence htheta (by norm_num) hval hcusp helliptic hother

assert_no_sorry MeyerProblem.Appendix.thetaPeterssonNorm_translate_two
assert_no_sorry MeyerProblem.Appendix.thetaPeterssonNorm_inversion
assert_no_sorry MeyerProblem.Appendix.thetaPeterssonNorm_ThetaGroup
assert_no_sorry MeyerProblem.Appendix.thetaRescaledFun_I_eq_zero_of_negative
assert_no_sorry MeyerProblem.Appendix.theta_add_index_le_of_valence
assert_no_sorry MeyerProblem.Appendix.theta_le_one_eighth_of_valence
assert_no_sorry MeyerProblem.Appendix.theta_le_three_eighths_of_valence
assert_no_sorry MeyerProblem.Appendix.no_negative_sign_valence
assert_no_sorry MeyerProblem.Appendix.negativeAutomorphicSeries_eq_zero_of_valence
assert_no_sorry MeyerProblem.Appendix.finrank_negativeAutomorphicSeries_eq_zero_of_valence
assert_no_sorry MeyerProblem.Appendix.no_cancelled_leading_coefficient_valence
assert_no_sorry MeyerProblem.Appendix.coeff_zero_ne_zero_of_valence
assert_no_sorry MeyerProblem.Appendix.eq_smul_of_uniform_valence
assert_no_sorry MeyerProblem.Appendix.finrank_automorphicSeries_le_one_of_uniform_valence

end MeyerProblem.Checks.AppendixValence
