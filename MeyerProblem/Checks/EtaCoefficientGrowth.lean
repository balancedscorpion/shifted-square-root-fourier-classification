import MeyerProblem.Modular.EtaCoefficientGrowth
import Mathlib.Util.AssertNoSorry

/-!
# Generalized eta-product coefficient-growth regression checks

Checks the explicit quadratic estimate obtained from the exact coefficient integral and its
packaging as polynomial growth throughout the admissible parameter range.
-/

namespace MeyerProblem.Checks

noncomputable section

open MeyerProblem.Modular

example (kappa theta : ℝ) (hkappa0 : 0 < kappa) (hkappa2 : kappa < 2)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hs : 0 ≤ cuspHalfOrder kappa theta) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖Eta.generalizedEtaCoeff kappa theta n‖ ≤ C * ((n : ℝ) + 1) ^ 2 :=
  exists_generalizedEtaCoeff_quadratic_bound
    kappa theta hkappa0 hkappa2 htheta0 htheta1 hs

example (kappa theta : ℝ) (hkappa0 : 0 < kappa) (hkappa2 : kappa < 2)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hs : 0 ≤ kappa / 2 - 2 * theta) :
    PolynomialGrowth (Eta.generalizedEtaCoeff kappa theta) :=
  polynomialGrowth_generalizedEtaCoeff hkappa0 hkappa2 htheta0 htheta1 hs

assert_no_sorry MeyerProblem.Modular.exists_generalizedEtaCoeff_quadratic_bound
assert_no_sorry MeyerProblem.Modular.polynomialGrowth_generalizedEtaCoeff

end

end MeyerProblem.Checks
