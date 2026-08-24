import MeyerProblem.Eta.CuspConstants
import Mathlib.Util.AssertNoSorry

/-!
# Eta cusp-half constant regression checks

Regression checks for the three canonical-log transformation constants at the cusp-half map,
including the bridge between the right- and upper-half-plane logarithms.
-/

namespace MeyerProblem.Checks

noncomputable section

open Complex MeyerProblem.Eta

example (z : UpperHalfPlane) :
    canonicalLog (sigma z : ℂ) =
      canonicalLog (z : ℂ) + (1 / 2 : ℂ) * cuspHalfLog z + cuspLogConstant1 :=
  canonicalLog_sigma z

example (z : UpperHalfPlane) :
    canonicalLog (2 * (sigma z : ℂ)) =
      canonicalLog (2 * (z : ℂ)) + (1 / 2 : ℂ) * cuspHalfLog z + cuspLogConstant2 :=
  canonicalLog_two_mul_sigma z

example (z : UpperHalfPlane) :
    canonicalLog (4 * (sigma z : ℂ)) =
      canonicalLog (halfTranslate z : ℂ) +
        (1 / 2 : ℂ) * cuspHalfLog z + cuspLogConstant3 :=
  canonicalLog_four_mul_sigma z

example (z : UpperHalfPlane) :
    LogR (-Complex.I * (z : ℂ)) = LogH z - (Real.pi : ℂ) * Complex.I / 2 :=
  LogR_neg_I_eq_LogH_sub z

example (r : ℝ) (z : UpperHalfPlane) :
    Complex.exp ((r : ℂ) * LogR (-Complex.I * (z : ℂ))) =
      Complex.exp (-(r : ℂ) * ((Real.pi : ℂ) * Complex.I / 2)) *
        Complex.exp ((r : ℂ) * LogH z) :=
  exp_real_mul_LogR_neg_I r z

example : ‖cuspConstant3‖ = 1 / Real.sqrt 2 :=
  norm_cuspConstant3

assert_no_sorry MeyerProblem.Eta.LogR_neg_I_eq_LogH_sub
assert_no_sorry MeyerProblem.Eta.exp_real_mul_LogR_neg_I
assert_no_sorry MeyerProblem.Eta.LogR_add_shiftedInversion
assert_no_sorry MeyerProblem.Eta.canonicalLog_cuspMap_nat
assert_no_sorry MeyerProblem.Eta.canonicalLog_sigma
assert_no_sorry MeyerProblem.Eta.canonicalLog_two_mul_sigma
assert_no_sorry MeyerProblem.Eta.canonicalLog_four_mul_sigma
assert_no_sorry MeyerProblem.Eta.cuspConstant1_eq
assert_no_sorry MeyerProblem.Eta.cuspConstant2_eq
assert_no_sorry MeyerProblem.Eta.cuspConstant3_eq
assert_no_sorry MeyerProblem.Eta.norm_cuspConstant3

end

end MeyerProblem.Checks
