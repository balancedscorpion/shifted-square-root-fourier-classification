import MeyerProblem.Series.MeasureSeriesCorrespondence
import Mathlib.Util.AssertNoSorry

/-!
# Measure-series correspondence regression checks
-/

namespace MeyerProblem.Checks

noncomputable section

open MeyerProblem

example {theta : ℝ} (htheta : 0 ≤ theta)
    (a : EvenAtomicData theta) (z : UpperHalfPlane) :
    EvenAtomicData.toTemperedDistribution htheta a (Gaussian.gaussian z) =
      2 * ShiftedQSeries.sum a theta z :=
  evenAtomic_gaussian_pairing htheta a z

example {theta : ℝ} (htheta : 0 ≤ theta)
    (a : OddAtomicData theta) (z : UpperHalfPlane) :
    OddAtomicData.toTemperedDistribution htheta a (Gaussian.oddGaussian z) =
      2 * ShiftedQSeries.sum (OddAtomicData.radiusWeighted htheta a) theta z :=
  oddAtomic_oddGaussian_pairing htheta a z

example {theta : ℝ} (htheta : 0 < theta) :
    OddAtomicData theta ≃ₗ[ℂ] PolynomialGrowthSequence :=
  OddAtomicData.radiusWeightEquiv htheta

example {theta : ℝ} (htheta : 0 < theta)
    (w : FourierEigenvalue) (hw : w = .one ∨ w = .negOne) :
    Function.Injective (realSectorToAutomorphicSeries htheta w hw) :=
  realSectorToAutomorphicSeries_injective htheta w hw

example {theta : ℝ} (htheta : 0 < theta)
    (w : FourierEigenvalue) (hw : w = .I ∨ w = .negI) :
    Function.Injective (imaginarySectorToAutomorphicSeries htheta w hw) :=
  imaginarySectorToAutomorphicSeries_injective htheta w hw

example : Complex.I * (-Complex.I) = 1 := by
  rw [mul_neg, Complex.I_mul_I, neg_neg]

assert_no_sorry MeyerProblem.OddAtomicData.radiusWeighted
assert_no_sorry MeyerProblem.OddAtomicData.radiusUnweighted
assert_no_sorry MeyerProblem.OddAtomicData.radiusWeightEquiv
assert_no_sorry MeyerProblem.evenAtomic_gaussian_pairing
assert_no_sorry MeyerProblem.oddAtomic_oddGaussian_pairing
assert_no_sorry MeyerProblem.meyerSector_fourier_physical
assert_no_sorry MeyerProblem.realSector_frickeCondition
assert_no_sorry MeyerProblem.imaginarySector_frickeCondition
assert_no_sorry MeyerProblem.realSectorToAutomorphicSeries
assert_no_sorry MeyerProblem.realSectorToAutomorphicSeries_injective
assert_no_sorry MeyerProblem.imaginarySectorToAutomorphicSeries
assert_no_sorry MeyerProblem.imaginarySectorToAutomorphicSeries_injective

end

end MeyerProblem.Checks
