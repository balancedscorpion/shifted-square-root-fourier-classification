import MeyerProblem.Modular.CuspHalfExpansion
import Mathlib.Util.AssertNoSorry

/-!
# Analytic cusp-half expansion regression checks
-/

namespace MeyerProblem.Checks

noncomputable section

open Filter MeyerProblem.Modular

example (kappa theta : ℝ) :
    Function.Periodic
      (cuspHalfNormalizedTail kappa theta ∘ UpperHalfPlane.ofComplex) 1 :=
  cuspHalfNormalizedTail_periodic_comp_ofComplex kappa theta

example (kappa theta : ℝ) :
    Tendsto (cuspHalfNormalizedTail kappa theta)
      UpperHalfPlane.atImInfty (nhds 1) :=
  tendsto_cuspHalfNormalizedTail_atImInfty kappa theta

example (kappa theta : ℝ) : cuspHalfDiskFactor kappa theta 0 = 1 :=
  cuspHalfDiskFactor_zero kappa theta

example (kappa theta : ℝ) (q : ℂ) (hq : ‖q‖ < 1) :
    cuspHalfDiskFactor kappa theta q ≠ 0 :=
  cuspHalfDiskFactor_ne_zero hq

example (kappa theta : ℝ) : cuspHalfTailCoeff kappa theta 0 = 1 :=
  cuspHalfTailCoeff_zero kappa theta

example (kappa theta : ℝ) :
    ∃ A : ℝ, ∀ z : UpperHalfPlane, A ≤ z.im →
      (1 / 2 : ℝ) < ‖cuspHalfNormalizedTail kappa theta z‖ ∧
        ‖cuspHalfNormalizedTail kappa theta z‖ < 3 / 2 :=
  exists_cuspHalfNormalizedTail_twoSided kappa theta

assert_no_sorry MeyerProblem.Modular.cuspHalfNormalizedTailOn_add_one
assert_no_sorry MeyerProblem.Modular.cuspHalfNormalizedTail_periodic_comp_ofComplex
assert_no_sorry MeyerProblem.Modular.mdifferentiable_cuspHalfNormalizedTail
assert_no_sorry MeyerProblem.Modular.tendsto_cuspHalfNormalizedTail_atImInfty
assert_no_sorry MeyerProblem.Modular.isBoundedAtImInfty_cuspHalfNormalizedTail
assert_no_sorry MeyerProblem.Modular.analyticAt_cuspHalfDiskFactor_zero
assert_no_sorry MeyerProblem.Modular.cuspHalfDiskFactor_ne_zero
assert_no_sorry MeyerProblem.Modular.hasSum_cuspHalfTailCoeff
assert_no_sorry MeyerProblem.Modular.cuspHalfTailCoeff_zero
assert_no_sorry MeyerProblem.Modular.exists_cuspHalfNormalizedTail_twoSided

end

end MeyerProblem.Checks
