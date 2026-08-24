import MeyerProblem.Modular.WeightZeroHalfCusp
import Mathlib.Util.AssertNoSorry

/-!
# Half-cusp weight-zero quotient regression checks
-/

namespace MeyerProblem.Checks

noncomputable section

open Complex Filter Function Matrix Matrix.SpecialLinearGroup OnePoint
open scoped Manifold MatrixGroups Real Topology
open MeyerProblem.Modular

variable {kappa theta : ℝ} {epsilon : ℂ}

example (kappa theta : ℝ) (hkappa : 0 ≤ kappa) :
    ∃ A : ℝ, ∀ z : UpperHalfPlane, A ≤ z.im → 0 ≤ z.re → z.re ≤ 1 →
      ‖cuspHalfLeadingConstant kappa theta‖ * (1 / 2 : ℝ) * (2 * z.im) ^ kappa *
          Real.exp (-2 * Real.pi * cuspHalfOrder kappa theta * z.im) <
        ‖Eta.generalizedEtaProduct kappa theta (sigma • z)‖ ∧
      ‖Eta.generalizedEtaProduct kappa theta (sigma • z)‖ <
        ‖cuspHalfLeadingConstant kappa theta‖ * (3 / 2 : ℝ) * (5 * z.im) ^ kappa *
          Real.exp (-2 * Real.pi * cuspHalfOrder kappa theta * z.im) :=
  phi_cusp_half_asymptotic kappa theta hkappa

example (f : AutomorphicSeries kappa theta epsilon)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N : ℕ, ∃ A : ℝ, ∀ z : UpperHalfPlane,
      A ≤ z.im → 0 ≤ z.re → z.re ≤ 1 →
        ‖halfCuspQuotientPullback f z‖ ≤
          K * z.im ^ N *
            Real.exp (2 * Real.pi * cuspHalfOrder kappa theta * z.im) :=
  exists_halfCuspQuotient_bound_on_strip f hkappa htheta

example (f : AutomorphicSeries kappa theta epsilon)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon ^ 2 = 1) (hs : cuspHalfOrder kappa theta < 1) :
    UpperHalfPlane.IsZeroAtImInfty (halfCuspQuotientTwist f) :=
  halfCuspQuotientTwist_isZeroAtImInfty f hkappa htheta hepsilon hs

example (f : AutomorphicSeries kappa theta epsilon)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon ^ 2 = 1) (hs : cuspHalfOrder kappa theta < 1) :
    UpperHalfPlane.IsBoundedAtImInfty (halfCuspQuotientPullback f) :=
  isBoundedAtImInfty_halfCuspQuotientPullback f hkappa htheta hepsilon hs

example (f : AutomorphicSeries kappa theta epsilon)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon ^ 2 = 1) (hs : cuspHalfOrder kappa theta < 1) :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (halfCuspQuotientPullback f)) 0 :=
  analyticAt_cuspFunction_halfCuspQuotientPullback f hkappa htheta hepsilon hs

example (f : AutomorphicSeries kappa theta epsilon)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon ^ 2 = 1) (hs : cuspHalfOrder kappa theta < 1) :
    OnePoint.IsBoundedAt halfCusp (weightZeroQuotient f) 0 :=
  weightZeroQuotient_isBoundedAt_halfCusp f hkappa htheta hepsilon hs

example (f : AutomorphicSeries kappa theta epsilon)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon ^ 2 = 1) (hs : cuspHalfOrder kappa theta < 0) :
    UpperHalfPlane.IsZeroAtImInfty (halfCuspQuotientPullback f) :=
  halfCuspQuotientPullback_isZeroAtImInfty_of_order_neg
    f hkappa htheta hepsilon hs

example (f : AutomorphicSeries kappa theta epsilon)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon ^ 2 = 1) (hs : cuspHalfOrder kappa theta < 0) :
    OnePoint.IsZeroAt halfCusp (weightZeroQuotient f) 0 :=
  weightZeroQuotient_isZeroAt_halfCusp_of_order_neg
    f hkappa htheta hepsilon hs

assert_no_sorry MeyerProblem.Modular.halfCuspQuotientPullback_apply
assert_no_sorry MeyerProblem.Modular.mdifferentiable_halfCuspQuotientPullback
assert_no_sorry MeyerProblem.Modular.halfCuspQuotientPullback_periodic
assert_no_sorry MeyerProblem.Modular.halfCuspQuotientTwist_apply
assert_no_sorry MeyerProblem.Modular.halfCuspQuotientTwist_periodic
assert_no_sorry MeyerProblem.Modular.mdifferentiable_halfCuspQuotientTwist
assert_no_sorry MeyerProblem.Modular.norm_generalizedEtaProduct_sigma_factorization
assert_no_sorry MeyerProblem.Modular.phi_cusp_half_asymptotic
assert_no_sorry MeyerProblem.Modular.exists_halfCuspQuotient_bound_on_strip
assert_no_sorry MeyerProblem.Modular.halfCuspQuotientTwist_isZeroAtImInfty
assert_no_sorry MeyerProblem.Modular.isBoundedAtImInfty_halfCuspQuotientPullback
assert_no_sorry MeyerProblem.Modular.analyticAt_cuspFunction_halfCuspQuotientPullback
assert_no_sorry MeyerProblem.Modular.weightZeroQuotient_isBoundedAt_halfCusp
assert_no_sorry MeyerProblem.Modular.halfCuspQuotientPullback_isZeroAtImInfty_of_order_neg
assert_no_sorry MeyerProblem.Modular.cuspFunction_halfCuspQuotientPullback_zero_of_order_neg
assert_no_sorry MeyerProblem.Modular.weightZeroQuotient_isZeroAt_halfCusp_of_order_neg

end

end MeyerProblem.Checks
