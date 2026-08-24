import MeyerProblem.Eta.GeneralizedProduct
import Mathlib.Util.AssertNoSorry

/-!
# Eta-logarithm and generalized-product regression checks
-/

namespace MeyerProblem.Checks

noncomputable section

open Complex MeyerProblem.Eta Set
open scoped Manifold

example (z : UpperHalfPlane) :
    Complex.exp (logEta z) = ModularForm.eta z :=
  exp_logEta z

example (y : ℝ) (hy : 0 < y) :
    (canonicalLog (Complex.I * (y : ℂ))).im = 0 :=
  canonicalLog_I_mul_im y hy

example (z : UpperHalfPlane) :
    canonicalLog (-1 / (z : ℂ)) =
      canonicalLog z + (1 / 2 : ℂ) * LogR (-Complex.I * (z : ℂ)) :=
  canonicalLog_S z

example (z : UpperHalfPlane) :
    etaRealPow (-1 / 2) (inversion z) =
      rightHalfPower (-Complex.I * (z : ℂ)) ((-1 / 2 : ℝ) / 2) *
        etaRealPow (-1 / 2) z :=
  etaRealPow_S (-1 / 2) z

example (z : UpperHalfPlane) :
    etaRealPow (3 / 2) ((1 : ℝ) +ᵥ z) =
      Complex.exp (((3 / 2 : ℝ) : ℂ) *
        ((Real.pi : ℂ) * Complex.I / 12)) * etaRealPow (3 / 2) z :=
  etaRealPow_vadd_one (3 / 2) z

example (kappa theta : ℝ) :
    exponentA kappa theta + exponentB kappa theta / 2 = kappa :=
  exponentA_add_half_exponentB kappa theta

example (kappa theta : ℝ) (z : UpperHalfPlane) :
    generalizedEtaProduct kappa theta ((1 : ℝ) +ᵥ z) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * theta) *
        generalizedEtaProduct kappa theta z :=
  generalizedEtaProduct_vadd_one kappa theta z

example (kappa theta : ℝ) (z : UpperHalfPlane) :
    generalizedEtaProduct kappa theta (frickeFour z) =
      rightHalfPower (upperToRightHalfPlane z) kappa *
        generalizedEtaProduct kappa theta z :=
  generalizedEtaProduct_frickeFour kappa theta z

example (kappa theta : ℝ) (z : UpperHalfPlane) :
    generalizedEtaProduct kappa theta z =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * theta * (z : ℂ)) *
        generalizedEtaTailOn kappa theta z :=
  generalizedEtaProduct_eq_leading_mul_tail kappa theta z

assert_no_sorry MeyerProblem.Eta.canonicalLog
assert_no_sorry MeyerProblem.Eta.summableLocallyUniformlyOn_log_one_sub_eta_q
assert_no_sorry MeyerProblem.Eta.differentiableOn_canonicalLog
assert_no_sorry MeyerProblem.Eta.exp_canonicalLog
assert_no_sorry MeyerProblem.Eta.canonicalLog_add_one
assert_no_sorry MeyerProblem.Eta.canonicalLog_I_mul_im
assert_no_sorry MeyerProblem.Eta.canonicalLog_unique
assert_no_sorry MeyerProblem.Eta.LogR_neg_I_mul
assert_no_sorry MeyerProblem.Eta.exp_half_LogR_neg_I_mul
assert_no_sorry MeyerProblem.Eta.canonicalLog_S
assert_no_sorry MeyerProblem.Eta.etaRealPow
assert_no_sorry MeyerProblem.Eta.mdifferentiable_etaRealPow
assert_no_sorry MeyerProblem.Eta.etaRealPow_vadd_nat
assert_no_sorry MeyerProblem.Eta.etaRealPow_S
assert_no_sorry MeyerProblem.Eta.generalizedEtaProduct
assert_no_sorry MeyerProblem.Eta.generalizedEtaProduct_vadd_one
assert_no_sorry MeyerProblem.Eta.generalizedEtaProduct_frickeFour
assert_no_sorry MeyerProblem.Eta.generalizedEtaProduct_eq_leading_mul_tail
assert_no_sorry MeyerProblem.Eta.mdifferentiable_generalizedEtaProduct

end

end MeyerProblem.Checks
