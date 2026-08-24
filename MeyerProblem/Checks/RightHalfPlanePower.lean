import MeyerProblem.Analytic.RightHalfPlanePower
import Mathlib.Util.AssertNoSorry

/-!
# Right-half-plane logarithm and power regression checks
-/

namespace MeyerProblem.Checks

noncomputable section

example : upperToRightHalfPlane UpperHalfPlane.I = 2 := by
  simp [upperToRightHalfPlane, Complex.ext_iff]

example : LogR (2 : ℂ) = (Real.log 2 : ℂ) :=
  LogR_ofReal (by norm_num)

example (z : UpperHalfPlane) (a b : ℝ) :
    rightHalfPower (upperToRightHalfPlane z) (a + b) =
      rightHalfPower (upperToRightHalfPlane z) a *
        rightHalfPower (upperToRightHalfPlane z) b :=
  rightHalfPower_add (upperToRightHalfPlane_mem z) a b

assert_no_sorry MeyerProblem.exp_LogR
assert_no_sorry MeyerProblem.rightHalfPower_eq_cpow
assert_no_sorry MeyerProblem.norm_rightHalfPower
assert_no_sorry MeyerProblem.differentiableOn_rightHalfPower
assert_no_sorry MeyerProblem.upperToRightHalfPlane_mem

end


end MeyerProblem.Checks
