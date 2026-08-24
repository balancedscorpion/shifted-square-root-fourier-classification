import MeyerProblem.Eta.QExpansion
import Mathlib.Util.AssertNoSorry

/-!
# Generalized eta q-expansion regression checks
-/

namespace MeyerProblem.Checks

noncomputable section

open Complex MeyerProblem.Eta

example (kappa theta : ℝ) :
    Function.Periodic
      (generalizedEtaTail kappa theta ∘ UpperHalfPlane.ofComplex) 1 :=
  generalizedEtaTail_periodic_comp_ofComplex kappa theta

example (kappa theta : ℝ) :
    UpperHalfPlane.IsBoundedAtImInfty (generalizedEtaTail kappa theta) :=
  isBoundedAtImInfty_generalizedEtaTail kappa theta

example (kappa theta : ℝ) :
    Filter.Tendsto (generalizedEtaTail kappa theta)
      UpperHalfPlane.atImInfty (nhds 1) :=
  tendsto_generalizedEtaTail_atImInfty kappa theta

example (kappa theta : ℝ) (z : UpperHalfPlane) :
    HasSum
      (fun n : ℕ ↦ generalizedEtaCoeff kappa theta n *
        Complex.exp
          (2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) + theta) * (z : ℂ)))
      (generalizedEtaProduct kappa theta z) :=
  hasSum_generalizedEtaProduct kappa theta z

example (kappa theta : ℝ) : generalizedEtaCoeff kappa theta 0 = 1 :=
  generalizedEtaCoeff_zero kappa theta

example (kappa theta : ℝ) (n : ℕ) :
    generalizedEtaCoeff kappa theta n = generalizedEtaCoeff kappa theta n := by
  apply generalizedEtaCoeff_unique
  exact hasSum_generalizedEtaCoeff kappa theta

assert_no_sorry MeyerProblem.Eta.generalizedEtaTail_periodic_comp_ofComplex
assert_no_sorry MeyerProblem.Eta.mdifferentiable_generalizedEtaTail
assert_no_sorry MeyerProblem.Eta.isBoundedAtImInfty_generalizedEtaTail
assert_no_sorry MeyerProblem.Eta.tendsto_logProduct_scale_atImInfty
assert_no_sorry MeyerProblem.Eta.tendsto_generalizedEtaTail_atImInfty
assert_no_sorry MeyerProblem.Eta.hasSum_generalizedEtaCoeff
assert_no_sorry MeyerProblem.Eta.hasSum_generalizedEtaProduct
assert_no_sorry MeyerProblem.Eta.generalizedEtaCoeff_unique
assert_no_sorry MeyerProblem.Eta.generalizedEtaCoeff_zero

end

end MeyerProblem.Checks
