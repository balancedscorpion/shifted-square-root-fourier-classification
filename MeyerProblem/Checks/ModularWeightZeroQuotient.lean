import MeyerProblem.Modular.WeightZeroQuotient
import Mathlib.Util.AssertNoSorry

/-!
# Weight-zero quotient regression checks
-/

namespace MeyerProblem.Checks

noncomputable section

open Matrix.SpecialLinearGroup
open scoped Manifold MatrixGroups
open MeyerProblem.Modular

variable {kappa theta : ℝ} {epsilon : ℂ}

example (z : UpperHalfPlane) :
    Eta.frickeFour z = MeyerProblem.W4 z :=
  eta_frickeFour_eq_series_W4 z

example (z : UpperHalfPlane) :
    Modular.W4 z = MeyerProblem.W4 z :=
  modular_W4_eq_series_W4 z

example (f : AutomorphicSeries kappa theta epsilon) :
    MDiff (weightZeroQuotient f) :=
  mdifferentiable_weightZeroQuotient f

example (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) :
    weightZeroQuotient f (T • z) = weightZeroQuotient f z :=
  weightZeroQuotient_T f z

example (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) :
    weightZeroQuotient f (Modular.W4 z) = epsilon * weightZeroQuotient f z :=
  weightZeroQuotient_W4 f z

example (f : AutomorphicSeries kappa theta epsilon) (hepsilon : epsilon ^ 2 = 1)
    (z : UpperHalfPlane) :
    weightZeroQuotient f (U • z) = weightZeroQuotient f z :=
  weightZeroQuotient_U f hepsilon z

example (f : AutomorphicSeries kappa theta epsilon) (hepsilon : epsilon ^ 2 = 1)
    (gamma : SL(2, ℤ)) (hgamma : gamma ∈ Gamma0Four) (z : UpperHalfPlane) :
    weightZeroQuotient f (gamma • z) = weightZeroQuotient f z :=
  weightZeroQuotient_invariant f hepsilon gamma hgamma z

example (f : AutomorphicSeries kappa theta epsilon) (hepsilon : epsilon ^ 2 = 1) :
    Function.Periodic
      (halfCuspPullback (weightZeroQuotient f) ∘ UpperHalfPlane.ofComplex) 1 :=
  weightZeroQuotient_halfCusp_periodic f hepsilon

assert_no_sorry MeyerProblem.Modular.eta_frickeFour_eq_series_W4
assert_no_sorry MeyerProblem.Modular.modular_W4_eq_series_W4
assert_no_sorry MeyerProblem.Modular.weightZeroQuotient
assert_no_sorry MeyerProblem.Modular.mdifferentiable_automorphicSeries_toFun
assert_no_sorry MeyerProblem.Modular.mdifferentiable_weightZeroQuotient
assert_no_sorry MeyerProblem.Modular.weightZeroQuotient_T
assert_no_sorry MeyerProblem.Modular.weightZeroQuotient_periodic_comp_ofComplex
assert_no_sorry MeyerProblem.Modular.weightZeroQuotient_W4
assert_no_sorry MeyerProblem.Modular.weightZeroQuotient_U
assert_no_sorry MeyerProblem.Modular.weightZeroQuotient_invariant
assert_no_sorry MeyerProblem.Modular.weightZeroQuotient_invariant_of_ne_zero
assert_no_sorry MeyerProblem.Modular.weightZeroQuotient_halfCusp_vadd_one
assert_no_sorry MeyerProblem.Modular.weightZeroQuotient_halfCusp_periodic

end

end MeyerProblem.Checks
