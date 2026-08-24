import MeyerProblem.Classification.Generators
import Mathlib.Util.AssertNoSorry

/-!
# Canonical eta-generator regression checks

These checks pin the inclusive endpoints, the exact sector/series images, the nonzero generators,
the Fourier signs, and the physical coefficient formulas.
-/

namespace MeyerProblem.Checks

noncomputable section

open scoped FourierTransform
open MeyerProblem.Classification

example {theta : ℝ} (htheta : 0 < theta) (htheta8 : theta ≤ 1 / 8) :
    MeyerSector htheta.le .one :=
  evenGenerator theta htheta htheta8

example {theta : ℝ} (htheta : 0 < theta) (htheta38 : theta ≤ 3 / 8) :
    MeyerSector htheta.le .negI :=
  oddGenerator theta htheta htheta38

example {theta : ℝ} (htheta : 0 < theta) (htheta8 : theta ≤ 1 / 8) :
    oneSectorAutomorphicSeriesEquiv htheta (evenGenerator theta htheta htheta8) =
      evenEtaSeries theta htheta htheta8 :=
  oneSectorAutomorphicSeriesEquiv_evenGenerator theta htheta htheta8

example {theta : ℝ} (htheta : 0 < theta) (htheta38 : theta ≤ 3 / 8) :
    negISectorAutomorphicSeriesEquiv htheta (oddGenerator theta htheta htheta38) =
      oddEtaSeries theta htheta htheta38 :=
  negISectorAutomorphicSeriesEquiv_oddGenerator theta htheta htheta38

example {theta : ℝ} (htheta : 0 < theta) (htheta8 : theta ≤ 1 / 8) :
    evenGenerator theta htheta htheta8 ≠ 0 :=
  evenGenerator_ne_zero theta htheta htheta8

example {theta : ℝ} (htheta : 0 < theta) (htheta38 : theta ≤ 3 / 8) :
    oddGenerator theta htheta htheta38 ≠ 0 :=
  oddGenerator_ne_zero theta htheta htheta38

example : evenGenerator (1 / 8 : ℝ) (by norm_num) (by norm_num) ≠ 0 :=
  evenGenerator_ne_zero (1 / 8 : ℝ) (by norm_num) (by norm_num)

example : oddGenerator (3 / 8 : ℝ) (by norm_num) (by norm_num) ≠ 0 :=
  oddGenerator_ne_zero (3 / 8 : ℝ) (by norm_num) (by norm_num)

example {theta : ℝ} (htheta : 0 < theta) (htheta8 : theta ≤ 1 / 8) :
    meyerFourier htheta.le (evenGenerator theta htheta htheta8).1 =
      (evenGenerator theta htheta htheta8).1 :=
  meyerFourier_evenGenerator theta htheta htheta8

example {theta : ℝ} (htheta : 0 < theta) (htheta38 : theta ≤ 3 / 8) :
    meyerFourier htheta.le (oddGenerator theta htheta htheta38).1 =
      (-Complex.I) • (oddGenerator theta htheta htheta38).1 :=
  meyerFourier_oddGenerator theta htheta htheta38

example {theta : ℝ} (htheta : 0 < theta) (htheta8 : theta ≤ 1 / 8) :
    𝓕 (ShiftedAtomicData.toTemperedDistribution htheta.le
        (evenGenerator theta htheta htheta8).1.1.1) =
      ShiftedAtomicData.toTemperedDistribution htheta.le
        (evenGenerator theta htheta htheta8).1.1.1 :=
  evenGenerator_fourier theta htheta htheta8

example {theta : ℝ} (htheta : 0 < theta) (htheta38 : theta ≤ 3 / 8) :
    𝓕 (ShiftedAtomicData.toTemperedDistribution htheta.le
        (oddGenerator theta htheta htheta38).1.1.1) =
      (-Complex.I) • ShiftedAtomicData.toTemperedDistribution htheta.le
        (oddGenerator theta htheta htheta38).1.1.1 :=
  oddGenerator_fourier theta htheta htheta38

example {theta : ℝ} (htheta : 0 < theta) (htheta8 : theta ≤ 1 / 8) (n : ℕ) :
    (evenGenerator theta htheta htheta8).1.1.1.1.val n =
      Eta.generalizedEtaCoeff (1 / 2) theta n :=
  evenGenerator_positiveCoefficient theta htheta htheta8 n

example {theta : ℝ} (htheta : 0 < theta) (htheta38 : theta ≤ 3 / 8) (n : ℕ) :
    (oddGenerator theta htheta htheta38).1.1.1.1.val n =
      Eta.generalizedEtaCoeff (3 / 2) theta n / (shiftedRadius theta n : ℂ) :=
  oddGenerator_positiveCoefficient theta htheta htheta38 n

example {theta : ℝ} (htheta : 0 < theta) (htheta8 : theta ≤ 1 / 8) :
    (evenGenerator theta htheta htheta8).1.1.1.1.val 0 = 1 := by
  rw [evenGenerator_positiveCoefficient, Eta.generalizedEtaCoeff_zero]

example {theta : ℝ} (htheta : 0 < theta) (htheta38 : theta ≤ 3 / 8) :
    (oddGenerator theta htheta htheta38).1.1.1.1.val 0 ≠ 0 := by
  rw [oddGenerator_positiveCoefficient, Eta.generalizedEtaCoeff_zero]
  exact div_ne_zero one_ne_zero
    (Complex.ofReal_ne_zero.mpr (shiftedRadius_ne_zero htheta 0))

assert_no_sorry MeyerProblem.Classification.evenEtaSeries
assert_no_sorry MeyerProblem.Classification.oddEtaSeries
assert_no_sorry MeyerProblem.Classification.coeff_evenEtaSeries
assert_no_sorry MeyerProblem.Classification.coeff_oddEtaSeries
assert_no_sorry MeyerProblem.Classification.toFun_evenEtaSeries
assert_no_sorry MeyerProblem.Classification.toFun_oddEtaSeries
assert_no_sorry MeyerProblem.Classification.evenEtaSeries_ne_zero
assert_no_sorry MeyerProblem.Classification.oddEtaSeries_ne_zero
assert_no_sorry MeyerProblem.Classification.evenGenerator
assert_no_sorry MeyerProblem.Classification.oddGenerator
assert_no_sorry MeyerProblem.Classification.oneSectorAutomorphicSeriesEquiv_evenGenerator
assert_no_sorry MeyerProblem.Classification.negISectorAutomorphicSeriesEquiv_oddGenerator
assert_no_sorry MeyerProblem.Classification.evenGenerator_ne_zero
assert_no_sorry MeyerProblem.Classification.oddGenerator_ne_zero
assert_no_sorry MeyerProblem.Classification.evenGenerator_mem_oneSector
assert_no_sorry MeyerProblem.Classification.oddGenerator_mem_negISector
assert_no_sorry MeyerProblem.Classification.meyerFourier_evenGenerator
assert_no_sorry MeyerProblem.Classification.meyerFourier_oddGenerator
assert_no_sorry MeyerProblem.Classification.evenGenerator_fourier
assert_no_sorry MeyerProblem.Classification.oddGenerator_fourier
assert_no_sorry MeyerProblem.Classification.evenGenerator_physical
assert_no_sorry MeyerProblem.Classification.oddGenerator_physical
assert_no_sorry MeyerProblem.Classification.evenGenerator_positiveCoefficient
assert_no_sorry MeyerProblem.Classification.oddGenerator_positiveCoefficient

end

end MeyerProblem.Checks
