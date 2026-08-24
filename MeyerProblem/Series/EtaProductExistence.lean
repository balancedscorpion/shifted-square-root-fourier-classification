import MeyerProblem.Modular.EtaCoefficientGrowth
import MeyerProblem.Series.EtaProductSeries

/-!
# Unconditional eta-product automorphic series in the classification range

The real-weight cusp estimate supplies the sole growth hypothesis of the conditional constructor
in `EtaProductSeries`.  This file packages the resulting canonical nonzero element of
`AutomorphicSeries kappa theta 1` under the roadmap's exact parameter assumptions.
-/

namespace MeyerProblem

noncomputable section

/-- The canonical generalized eta product as an automorphic series throughout the admissible
parameter range. -/
def etaProductAutomorphicSeriesInRange
    (kappa theta : ℝ) (hkappa0 : 0 < kappa) (hkappa2 : kappa < 2)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hs : 0 ≤ kappa / 2 - 2 * theta) :
    AutomorphicSeries kappa theta (1 : ℂ) :=
  etaProductAutomorphicSeries kappa theta
    (Modular.polynomialGrowth_generalizedEtaCoeff
      hkappa0 hkappa2 htheta0 htheta1 hs)

namespace AutomorphicSeries

@[simp]
theorem coeff_etaProductAutomorphicSeriesInRange
    (kappa theta : ℝ) (hkappa0 : 0 < kappa) (hkappa2 : kappa < 2)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hs : 0 ≤ kappa / 2 - 2 * theta) (n : ℕ) :
    coeff (etaProductAutomorphicSeriesInRange kappa theta
      hkappa0 hkappa2 htheta0 htheta1 hs) n =
        Eta.generalizedEtaCoeff kappa theta n :=
  coeff_etaProductAutomorphicSeries kappa theta _ n

@[simp]
theorem toFun_etaProductAutomorphicSeriesInRange
    (kappa theta : ℝ) (hkappa0 : 0 < kappa) (hkappa2 : kappa < 2)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hs : 0 ≤ kappa / 2 - 2 * theta) (z : UpperHalfPlane) :
    toFun (etaProductAutomorphicSeriesInRange kappa theta
      hkappa0 hkappa2 htheta0 htheta1 hs) z =
        Eta.generalizedEtaProduct kappa theta z :=
  toFun_etaProductAutomorphicSeries kappa theta _ z

@[simp]
theorem coeff_zero_etaProductAutomorphicSeriesInRange
    (kappa theta : ℝ) (hkappa0 : 0 < kappa) (hkappa2 : kappa < 2)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hs : 0 ≤ kappa / 2 - 2 * theta) :
    coeff (etaProductAutomorphicSeriesInRange kappa theta
      hkappa0 hkappa2 htheta0 htheta1 hs) 0 = 1 :=
  coeff_zero_etaProductAutomorphicSeries kappa theta _

theorem etaProductAutomorphicSeriesInRange_ne_zero
    (kappa theta : ℝ) (hkappa0 : 0 < kappa) (hkappa2 : kappa < 2)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hs : 0 ≤ kappa / 2 - 2 * theta) :
    etaProductAutomorphicSeriesInRange kappa theta
      hkappa0 hkappa2 htheta0 htheta1 hs ≠ 0 :=
  etaProductAutomorphicSeries_ne_zero kappa theta _

end AutomorphicSeries

/-- Roadmap gate M16: the generalized eta product is a nonzero positive-sign automorphic series
whenever its half-cusp order is nonnegative. -/
theorem phi_mem_positiveAutomorphicSeries
    (kappa theta : ℝ) (hkappa0 : 0 < kappa) (hkappa2 : kappa < 2)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hs : 0 ≤ kappa / 2 - 2 * theta) :
    ∃ f : AutomorphicSeries kappa theta (1 : ℂ),
      (∀ n : ℕ, AutomorphicSeries.coeff f n = Eta.generalizedEtaCoeff kappa theta n) ∧
        (∀ z : UpperHalfPlane,
          AutomorphicSeries.toFun f z = Eta.generalizedEtaProduct kappa theta z) ∧
            f ≠ 0 := by
  refine ⟨etaProductAutomorphicSeriesInRange kappa theta
    hkappa0 hkappa2 htheta0 htheta1 hs, ?_, ?_, ?_⟩
  · exact AutomorphicSeries.coeff_etaProductAutomorphicSeriesInRange
      kappa theta hkappa0 hkappa2 htheta0 htheta1 hs
  · exact AutomorphicSeries.toFun_etaProductAutomorphicSeriesInRange
      kappa theta hkappa0 hkappa2 htheta0 htheta1 hs
  · exact AutomorphicSeries.etaProductAutomorphicSeriesInRange_ne_zero
      kappa theta hkappa0 hkappa2 htheta0 htheta1 hs

end

end MeyerProblem
