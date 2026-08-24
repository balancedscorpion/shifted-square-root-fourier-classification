import MeyerProblem.Series.MeasureSeriesEquivalence
import Mathlib.Util.AssertNoSorry

/-!
# Measure-series linear-equivalence regression checks

These checks pin both inverse laws and the exact Fricke signs associated with all four Fourier
sectors.
-/

namespace MeyerProblem.Checks

noncomputable section

open MeyerProblem

example {theta : ℝ} (htheta : 0 < theta) :
    MeyerSector htheta.le .one ≃ₗ[ℂ] AutomorphicSeries (1 / 2) theta 1 :=
  oneSectorAutomorphicSeriesEquiv htheta

example {theta : ℝ} (htheta : 0 < theta) :
    MeyerSector htheta.le .negOne ≃ₗ[ℂ] AutomorphicSeries (1 / 2) theta (-1) :=
  negOneSectorAutomorphicSeriesEquiv htheta

example {theta : ℝ} (htheta : 0 < theta) :
    MeyerSector htheta.le .I ≃ₗ[ℂ] AutomorphicSeries (3 / 2) theta (-1) :=
  iSectorAutomorphicSeriesEquiv htheta

example {theta : ℝ} (htheta : 0 < theta) :
    MeyerSector htheta.le .negI ≃ₗ[ℂ] AutomorphicSeries (3 / 2) theta 1 :=
  negISectorAutomorphicSeriesEquiv htheta

example {theta : ℝ} (htheta : 0 < theta) (w : FourierEigenvalue)
    (hw : w = .one ∨ w = .negOne)
    (f : AutomorphicSeries (1 / 2) theta w.value) :
    realSectorToAutomorphicSeries htheta w hw
        (realAutomorphicSeriesToSector htheta w hw f) = f := by
  exact realSectorToAutomorphicSeries_realAutomorphicSeriesToSector htheta w hw f

example {theta : ℝ} (htheta : 0 < theta) (w : FourierEigenvalue)
    (hw : w = .one ∨ w = .negOne) (x : MeyerSector htheta.le w) :
    realAutomorphicSeriesToSector htheta w hw
        (realSectorToAutomorphicSeries htheta w hw x) = x := by
  exact realAutomorphicSeriesToSector_realSectorToAutomorphicSeries htheta w hw x

example {theta : ℝ} (htheta : 0 < theta) (w : FourierEigenvalue)
    (hw : w = .I ∨ w = .negI)
    (f : AutomorphicSeries (3 / 2) theta (Complex.I * w.value)) :
    imaginarySectorToAutomorphicSeries htheta w hw
        (imaginaryAutomorphicSeriesToSector htheta w hw f) = f := by
  exact imaginarySectorToAutomorphicSeries_imaginaryAutomorphicSeriesToSector
    htheta w hw f

example {theta : ℝ} (htheta : 0 < theta) (w : FourierEigenvalue)
    (hw : w = .I ∨ w = .negI) (x : MeyerSector htheta.le w) :
    imaginaryAutomorphicSeriesToSector htheta w hw
        (imaginarySectorToAutomorphicSeries htheta w hw x) = x := by
  exact imaginaryAutomorphicSeriesToSector_imaginarySectorToAutomorphicSeries
    htheta w hw x

example : Complex.I * FourierEigenvalue.I.value = -1 :=
  imaginaryFrickeParameter_I

example : Complex.I * FourierEigenvalue.negI.value = 1 :=
  imaginaryFrickeParameter_negI

assert_no_sorry MeyerProblem.temperedReflection_fourier
assert_no_sorry MeyerProblem.Gaussian.gaussian_positiveScaleParameter
assert_no_sorry MeyerProblem.Gaussian.oddGaussian_positiveScaleParameter
assert_no_sorry MeyerProblem.realAutomorphicSeries_fourier_eigen
assert_no_sorry MeyerProblem.imaginaryAutomorphicSeries_fourier_eigen
assert_no_sorry MeyerProblem.realAutomorphicSeriesToMeyerSpace
assert_no_sorry MeyerProblem.imaginaryAutomorphicSeriesToMeyerSpace
assert_no_sorry MeyerProblem.realAutomorphicSeriesToSector
assert_no_sorry MeyerProblem.imaginaryAutomorphicSeriesToSector
assert_no_sorry MeyerProblem.realSectorToAutomorphicSeries_realAutomorphicSeriesToSector
assert_no_sorry MeyerProblem.realAutomorphicSeriesToSector_realSectorToAutomorphicSeries
assert_no_sorry MeyerProblem.imaginarySectorToAutomorphicSeries_imaginaryAutomorphicSeriesToSector
assert_no_sorry MeyerProblem.imaginaryAutomorphicSeriesToSector_imaginarySectorToAutomorphicSeries
assert_no_sorry MeyerProblem.realSectorAutomorphicSeriesEquiv
assert_no_sorry MeyerProblem.imaginarySectorAutomorphicSeriesEquiv
assert_no_sorry MeyerProblem.imaginaryFrickeParameter_I
assert_no_sorry MeyerProblem.imaginaryFrickeParameter_negI
assert_no_sorry MeyerProblem.oneSectorAutomorphicSeriesEquiv
assert_no_sorry MeyerProblem.negOneSectorAutomorphicSeriesEquiv
assert_no_sorry MeyerProblem.iSectorAutomorphicSeriesEquiv
assert_no_sorry MeyerProblem.negISectorAutomorphicSeriesEquiv

end

end MeyerProblem.Checks
