import MeyerProblem.Series.EtaProductExistence
import Mathlib.Util.AssertNoSorry

/-!
# Unconditional eta-product automorphic-series regression checks

Checks the canonical in-range series, its exact coefficient and function identifications, its
nonzero constant coefficient, and the positive-sign existence theorem used by the roadmap.
-/

namespace MeyerProblem.Checks

noncomputable section

open MeyerProblem.AutomorphicSeries

variable (kappa theta : ℝ) (hkappa0 : 0 < kappa) (hkappa2 : kappa < 2)
  (htheta0 : 0 < theta) (htheta1 : theta < 1)
  (hs : 0 ≤ kappa / 2 - 2 * theta)

example : AutomorphicSeries kappa theta (1 : ℂ) :=
  etaProductAutomorphicSeriesInRange kappa theta
    hkappa0 hkappa2 htheta0 htheta1 hs

example (n : ℕ) :
    coeff (etaProductAutomorphicSeriesInRange kappa theta
      hkappa0 hkappa2 htheta0 htheta1 hs) n =
        Eta.generalizedEtaCoeff kappa theta n :=
  coeff_etaProductAutomorphicSeriesInRange
    kappa theta hkappa0 hkappa2 htheta0 htheta1 hs n

example (z : UpperHalfPlane) :
    toFun (etaProductAutomorphicSeriesInRange kappa theta
      hkappa0 hkappa2 htheta0 htheta1 hs) z =
        Eta.generalizedEtaProduct kappa theta z :=
  toFun_etaProductAutomorphicSeriesInRange
    kappa theta hkappa0 hkappa2 htheta0 htheta1 hs z

example :
    coeff (etaProductAutomorphicSeriesInRange kappa theta
      hkappa0 hkappa2 htheta0 htheta1 hs) 0 = 1 :=
  coeff_zero_etaProductAutomorphicSeriesInRange
    kappa theta hkappa0 hkappa2 htheta0 htheta1 hs

example :
    coeff (etaProductAutomorphicSeriesInRange kappa theta
      hkappa0 hkappa2 htheta0 htheta1 hs) 0 ≠ 0 := by
  rw [coeff_zero_etaProductAutomorphicSeriesInRange]
  exact one_ne_zero

example :
    etaProductAutomorphicSeriesInRange kappa theta
      hkappa0 hkappa2 htheta0 htheta1 hs ≠ 0 :=
  etaProductAutomorphicSeriesInRange_ne_zero
    kappa theta hkappa0 hkappa2 htheta0 htheta1 hs

example :
    ∃ f : AutomorphicSeries kappa theta (1 : ℂ),
      (∀ n : ℕ, coeff f n = Eta.generalizedEtaCoeff kappa theta n) ∧
        (∀ z : UpperHalfPlane,
          toFun f z = Eta.generalizedEtaProduct kappa theta z) ∧
            f ≠ 0 :=
  phi_mem_positiveAutomorphicSeries
    kappa theta hkappa0 hkappa2 htheta0 htheta1 hs

assert_no_sorry MeyerProblem.etaProductAutomorphicSeriesInRange
assert_no_sorry MeyerProblem.AutomorphicSeries.coeff_etaProductAutomorphicSeriesInRange
assert_no_sorry MeyerProblem.AutomorphicSeries.toFun_etaProductAutomorphicSeriesInRange
assert_no_sorry MeyerProblem.AutomorphicSeries.coeff_zero_etaProductAutomorphicSeriesInRange
assert_no_sorry MeyerProblem.AutomorphicSeries.etaProductAutomorphicSeriesInRange_ne_zero
assert_no_sorry MeyerProblem.phi_mem_positiveAutomorphicSeries

end

end MeyerProblem.Checks
