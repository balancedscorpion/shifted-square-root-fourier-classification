import MeyerProblem.Modular.WeightZeroCusps
import Mathlib.Util.AssertNoSorry

/-!
# Weight-zero cusp regression checks
-/

namespace MeyerProblem.Checks

noncomputable section

open Complex Filter OnePoint
open Matrix Matrix.SpecialLinearGroup
open scoped Manifold MatrixGroups Topology
open MeyerProblem.Modular

variable {kappa theta : ℝ} {epsilon : ℂ}

example (f : AutomorphicSeries kappa theta epsilon) :
    Tendsto (normalizedAutomorphicTail f) UpperHalfPlane.atImInfty
      (nhds (AutomorphicSeries.coeff f 0)) :=
  tendsto_normalizedAutomorphicTail_atImInfty f

example (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) :
    weightZeroQuotient f z =
      normalizedAutomorphicTail f z / Eta.generalizedEtaTail kappa theta z :=
  weightZeroQuotient_eq_normalizedTail_div f z

example (f : AutomorphicSeries kappa theta epsilon) :
    Tendsto (weightZeroQuotient f) UpperHalfPlane.atImInfty
      (nhds (AutomorphicSeries.coeff f 0)) :=
  tendsto_weightZeroQuotient_atImInfty f

example (f : AutomorphicSeries kappa theta epsilon) :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (weightZeroQuotient f)) 0 :=
  analyticAt_cuspFunction_weightZeroQuotient f

example (f : AutomorphicSeries kappa theta epsilon) :
    UpperHalfPlane.cuspFunction 1 (weightZeroQuotient f) 0 =
      AutomorphicSeries.coeff f 0 :=
  cuspFunction_weightZeroQuotient_zero f

example (z : UpperHalfPlane) :
    ModularGroup.S • z = Modular.W4 (quarter z) :=
  modular_S_smul_eq_W4_quarter z

example (kappa theta : ℝ) :
    Tendsto
      (fun z : UpperHalfPlane ↦
        Eta.generalizedEtaProduct kappa theta z /
          Complex.exp
            (2 * (Real.pi : ℂ) * Complex.I * theta * (z : ℂ)))
      UpperHalfPlane.atImInfty (nhds 1) :=
  phi_at_infty kappa theta

example (kappa theta : ℝ) :
    Tendsto
      (fun z : UpperHalfPlane ↦
        Eta.generalizedEtaProduct kappa theta (ModularGroup.S • z) /
          (rightHalfPower (upperToRightHalfPlane (quarter z)) kappa *
            Complex.exp
              (2 * (Real.pi : ℂ) * Complex.I * theta * (quarter z : ℂ))))
      UpperHalfPlane.atImInfty (nhds 1) :=
  phi_at_zero kappa theta

example (f : AutomorphicSeries kappa theta epsilon) :
    Tendsto (zeroCuspQuotientPullback f) UpperHalfPlane.atImInfty
      (nhds (epsilon * AutomorphicSeries.coeff f 0)) :=
  tendsto_zeroCuspQuotientPullback_atImInfty f

example (f : AutomorphicSeries kappa theta epsilon) (hepsilon : epsilon ^ 2 = 1) :
    Function.Periodic
      (zeroCuspQuotientPullback f ∘ UpperHalfPlane.ofComplex) 4 :=
  zeroCuspQuotientPullback_periodic f hepsilon

example (f : AutomorphicSeries kappa theta epsilon) (hepsilon : epsilon ^ 2 = 1) :
    AnalyticAt ℂ
      (UpperHalfPlane.cuspFunction 4 (zeroCuspQuotientPullback f)) 0 :=
  analyticAt_cuspFunction_zeroCuspQuotientPullback f hepsilon

example (f : AutomorphicSeries kappa theta epsilon) :
    OnePoint.IsBoundedAt infinityCusp (weightZeroQuotient f) 0 :=
  weightZeroQuotient_isBoundedAt_infinity f

example (f : AutomorphicSeries kappa theta epsilon) :
    OnePoint.IsBoundedAt zeroCusp (weightZeroQuotient f) 0 :=
  weightZeroQuotient_isBoundedAt_zero f

assert_no_sorry MeyerProblem.Modular.normalizedAutomorphicTail
assert_no_sorry MeyerProblem.Modular.normalizedAutomorphicTail_periodic
assert_no_sorry MeyerProblem.Modular.mdifferentiable_normalizedAutomorphicTail
assert_no_sorry MeyerProblem.Modular.isBoundedAtImInfty_normalizedAutomorphicTail
assert_no_sorry MeyerProblem.Modular.analyticAt_cuspFunction_normalizedAutomorphicTail
assert_no_sorry MeyerProblem.Modular.tendsto_normalizedAutomorphicTail_atImInfty
assert_no_sorry MeyerProblem.Modular.weightZeroQuotient_eq_normalizedTail_div
assert_no_sorry MeyerProblem.Modular.tendsto_weightZeroQuotient_atImInfty
assert_no_sorry MeyerProblem.Modular.isBoundedAtImInfty_weightZeroQuotient
assert_no_sorry MeyerProblem.Modular.analyticAt_cuspFunction_weightZeroQuotient
assert_no_sorry MeyerProblem.Modular.cuspFunction_weightZeroQuotient_zero
assert_no_sorry MeyerProblem.Modular.quarter
assert_no_sorry MeyerProblem.Modular.tendsto_quarter_atImInfty
assert_no_sorry MeyerProblem.Modular.modular_S_smul_eq_W4_quarter
assert_no_sorry MeyerProblem.Modular.phi_at_infty
assert_no_sorry MeyerProblem.Modular.phi_at_zero
assert_no_sorry MeyerProblem.Modular.zeroCuspQuotientPullback
assert_no_sorry MeyerProblem.Modular.tendsto_zeroCuspQuotientPullback_atImInfty
assert_no_sorry MeyerProblem.Modular.isBoundedAtImInfty_weightZeroQuotient_comp_S
assert_no_sorry MeyerProblem.Modular.mdifferentiable_zeroCuspQuotientPullback
assert_no_sorry MeyerProblem.Modular.S_mul_T_pow_four_eq_U_mul_S
assert_no_sorry MeyerProblem.Modular.zeroCuspQuotientPullback_vadd_four
assert_no_sorry MeyerProblem.Modular.zeroCuspQuotientPullback_periodic
assert_no_sorry MeyerProblem.Modular.analyticAt_cuspFunction_zeroCuspQuotientPullback
assert_no_sorry MeyerProblem.Modular.weightZeroQuotient_isBoundedAt_infinity
assert_no_sorry MeyerProblem.Modular.weightZeroQuotient_isBoundedAt_zero

end

end MeyerProblem.Checks
