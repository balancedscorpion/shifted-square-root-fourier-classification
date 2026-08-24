import MeyerProblem.Modular.CuspHalf
import Mathlib.Util.AssertNoSorry

/-!
# Cusp-half factorization regression checks

Checks the algebraic factorization of the generalized eta product at the cusp `1 / 2`, including
both exact branch constants and the zero-free normalized tail.
-/

namespace MeyerProblem.Checks

noncomputable section

open MeyerProblem.Modular

example (kappa theta : ℝ) :
    cuspHalfOrder kappa theta = kappa / 2 - 2 * theta :=
  rfl

example (kappa theta : ℝ) :
    cuspHalfCombinedLogConstant kappa theta =
      ((2 * kappa - 12 * theta : ℝ) : ℂ) * (Real.log 2 : ℂ) +
        ((kappa / 6 - 2 * theta : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I :=
  cuspHalfCombinedLogConstant_eq kappa theta

example (kappa theta : ℝ) :
    ‖cuspHalfCombinedConstant kappa theta‖ =
      Real.exp (-(MeyerProblem.Eta.exponentA kappa theta) * Real.log 2 / 2) :=
  norm_cuspHalfCombinedConstant kappa theta

example (kappa theta : ℝ) :
    ‖cuspHalfCombinedConstant kappa theta‖ =
      (2 : ℝ) ^ (2 * kappa - 12 * theta : ℝ) :=
  norm_cuspHalfCombinedConstant_eq_rpow kappa theta

example (kappa theta : ℝ) :
    cuspHalfLeadingLogConstant kappa theta =
      ((2 * kappa - 12 * theta : ℝ) : ℂ) * (Real.log 2 : ℂ) -
        (theta : ℂ) * (Real.pi : ℂ) * Complex.I :=
  cuspHalfLeadingLogConstant_eq kappa theta

example (kappa theta : ℝ) :
    ‖cuspHalfLeadingConstant kappa theta‖ =
      (2 : ℝ) ^ (2 * kappa - 12 * theta : ℝ) :=
  norm_cuspHalfLeadingConstant kappa theta

example (z : UpperHalfPlane) :
    Complex.exp (MeyerProblem.Eta.cuspHalfLog z) = 2 * (z : ℂ) + 1 :=
  exp_cuspHalfLog z

example (kappa theta : ℝ) (z : UpperHalfPlane) :
    MeyerProblem.Eta.generalizedEtaProduct kappa theta (MeyerProblem.Eta.sigma z) =
      cuspHalfCombinedConstant kappa theta *
        Complex.exp ((kappa : ℂ) * MeyerProblem.Eta.cuspHalfLog z) *
          Complex.exp (cuspHalfEtaLog kappa theta z) :=
  generalizedEtaProduct_sigma_branch kappa theta z

example (kappa theta : ℝ) (z : UpperHalfPlane) :
    MeyerProblem.Eta.generalizedEtaProduct kappa theta (MeyerProblem.Eta.sigma z) =
      cuspHalfLeadingConstant kappa theta *
        Complex.exp ((kappa : ℂ) * MeyerProblem.Eta.cuspHalfLog z) *
          Complex.exp
            (2 * (Real.pi : ℂ) * Complex.I *
              (cuspHalfOrder kappa theta : ℂ) * (z : ℂ)) *
            cuspHalfNormalizedTail kappa theta z :=
  generalizedEtaProduct_sigma_factorization kappa theta z

example (kappa theta : ℝ) (z : UpperHalfPlane) :
    cuspHalfNormalizedTail kappa theta z ≠ 0 :=
  cuspHalfNormalizedTail_ne_zero kappa theta z

assert_no_sorry MeyerProblem.Modular.cuspHalfOrder
assert_no_sorry MeyerProblem.Modular.exponentA_add_exponentB_eq_twelve_cuspHalfOrder
assert_no_sorry MeyerProblem.Modular.cuspHalfCombinedLogConstant_eq
assert_no_sorry MeyerProblem.Modular.cuspHalfCombinedConstant_eq_product
assert_no_sorry MeyerProblem.Modular.norm_cuspHalfCombinedConstant
assert_no_sorry MeyerProblem.Modular.norm_cuspHalfCombinedConstant_eq_rpow
assert_no_sorry MeyerProblem.Modular.cuspHalfEtaLog_eq
assert_no_sorry MeyerProblem.Modular.exp_cuspHalfEtaLog_eq
assert_no_sorry MeyerProblem.Modular.exp_cuspHalfLog
assert_no_sorry MeyerProblem.Modular.generalizedEtaProduct_sigma_branch
assert_no_sorry MeyerProblem.Modular.cuspHalfLeadingLogConstant_eq
assert_no_sorry MeyerProblem.Modular.norm_cuspHalfLeadingConstant
assert_no_sorry MeyerProblem.Modular.generalizedEtaProduct_sigma_factorization
assert_no_sorry MeyerProblem.Modular.cuspHalfNormalizedTail_ne_zero

end

end MeyerProblem.Checks
