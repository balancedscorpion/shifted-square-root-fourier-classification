import Mathlib.Util.AssertNoSorry
import MeyerProblem.Modular.Rigidity

/-!
# Weight-zero rigidity regression checks
-/

namespace MeyerProblem.Checks

noncomputable section

open Complex Matrix Matrix.SpecialLinearGroup OnePoint
open scoped Manifold MatrixGroups ModularForm
open MeyerProblem.Modular

variable {kappa theta : ℝ} {epsilon : ℂ}

example (f : AutomorphicSeries kappa theta epsilon) (hepsilon : epsilon ^ 2 = 1)
    (gamma : SL(2, ℤ)) (hgamma : gamma ∈ Gamma0Four) :
    weightZeroQuotient f ∣[(0 : ℤ)] gamma = weightZeroQuotient f :=
  weightZeroQuotient_slash_zero f hepsilon gamma hgamma

example (f : AutomorphicSeries kappa theta epsilon) (hepsilon : epsilon ^ 2 = 1)
    (hhalf : OnePoint.IsBoundedAt halfCusp (weightZeroQuotient f) 0) :
    ∃ c : ℂ, weightZeroQuotient f = Function.const UpperHalfPlane c :=
  exists_weightZeroQuotient_eq_const f hepsilon hhalf

example (f : AutomorphicSeries kappa theta epsilon) (hepsilon : epsilon ^ 2 = 1)
    (hhalf : OnePoint.IsBoundedAt halfCusp (weightZeroQuotient f) 0)
    (hepsilonOne : epsilon ≠ 1) : f = 0 :=
  automorphicSeries_eq_zero_of_epsilon_ne_one f hepsilon hhalf hepsilonOne

example (f : AutomorphicSeries kappa theta (1 : ℂ))
    (hhalf : OnePoint.IsBoundedAt halfCusp (weightZeroQuotient f) 0)
    (hcoeff : PolynomialGrowth (Eta.generalizedEtaCoeff kappa theta)) :
    ∃ c : ℂ, f = c • etaProductAutomorphicSeries kappa theta hcoeff :=
  automorphicSeries_eq_smul_etaProduct f hhalf hcoeff

example (f : AutomorphicSeries kappa theta (1 : ℂ))
    (hkappa0 : 0 < kappa) (hkappa2 : kappa < 2)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hs : 0 ≤ kappa / 2 - 2 * theta)
    (hhalf : OnePoint.IsBoundedAt halfCusp (weightZeroQuotient f) 0) :
    ∃ c : ℂ, f = c • etaProductAutomorphicSeriesInRange kappa theta
      hkappa0 hkappa2 htheta0 htheta1 hs :=
  automorphicSeries_eq_smul_etaProductInRange f
    hkappa0 hkappa2 htheta0 htheta1 hs hhalf

example (f : AutomorphicSeries kappa theta (-1 : ℂ))
    (hkappa0 : 0 < kappa) (hkappa2 : kappa < 2) (htheta0 : 0 < theta) :
    f = 0 :=
  negativeAutomorphicSeries_eq_zero f hkappa0 hkappa2 htheta0

example (f : AutomorphicSeries kappa theta (1 : ℂ))
    (hkappa0 : 0 < kappa) (hkappa2 : kappa < 2)
    (htheta0 : 0 < theta) (hs : cuspHalfOrder kappa theta < 0) :
    f = 0 :=
  positiveAutomorphicSeries_eq_zero_of_order_neg
    f hkappa0 hkappa2 htheta0 hs

assert_no_sorry MeyerProblem.Modular.weightZeroQuotient_slash_zero
assert_no_sorry MeyerProblem.Modular.weightZeroQuotient_isBoundedAt_all_cusps
assert_no_sorry MeyerProblem.Modular.quotientModularForm
assert_no_sorry MeyerProblem.Modular.exists_weightZeroQuotient_eq_const
assert_no_sorry MeyerProblem.Modular.automorphicSeries_eq_zero_of_epsilon_ne_one
assert_no_sorry MeyerProblem.Modular.automorphicSeries_eq_smul_etaProduct
assert_no_sorry MeyerProblem.Modular.automorphicSeries_eq_smul_etaProductInRange
assert_no_sorry MeyerProblem.Modular.cuspHalfOrder_lt_one_of_range
assert_no_sorry MeyerProblem.Modular.weightZeroQuotient_isBoundedAt_halfCusp_of_range
assert_no_sorry MeyerProblem.Modular.negativeAutomorphicSeries_eq_zero
assert_no_sorry MeyerProblem.Modular.positiveAutomorphicSeries_eq_zero_of_order_neg
assert_no_sorry MeyerProblem.Modular.positiveAutomorphicSeries_eq_smul_of_order_nonneg
assert_no_sorry MeyerProblem.Modular.automorphicSeries_rigidity

end

end MeyerProblem.Checks
