import MeyerProblem.Gaussian.Totality
import MeyerProblem.Series.MeasureSeriesCorrespondence

/-!
# Linear equivalences between Fourier sectors and automorphic series

The forward coefficient maps were constructed in `MeasureSeriesCorrespondence`.  This module
constructs their inverses.  A Fricke law implies the corresponding atomic distribution is a
Fourier eigendistribution because the difference annihilates every positive-scale Gaussian;
Gaussian totality then upgrades those pairing equalities to equality of tempered distributions.
-/

namespace MeyerProblem

noncomputable section

open Complex
open scoped FourierTransform

/-- Reflection commutes with the Fourier transform on tempered distributions. -/
theorem temperedReflection_fourier (T : TemperedDistribution ℝ ℂ) :
    temperedReflectionCLM (𝓕 T) = 𝓕 (temperedReflectionCLM T) := by
  calc
    temperedReflectionCLM (𝓕 T) = 𝓕 (𝓕 (𝓕 T)) :=
      (fourier_sq_eq_reflection (𝓕 T)).symm
    _ = 𝓕 (temperedReflectionCLM T) :=
      congrArg FourierTransform.fourier (fourier_sq_eq_reflection T)

namespace Gaussian

/-- The paper-normalized even Gaussian at a positive imaginary parameter is the real Gaussian
`exp (-a x²)`. -/
@[simp]
theorem gaussian_positiveScaleParameter (a : ℝ) (ha : 0 < a) :
    gaussian (positiveScaleParameter a ha) = realGaussian a ha := by
  ext x
  rw [gaussian_apply, realGaussian_apply]
  have hexponent :
      2 * (Real.pi : ℂ) * Complex.I * (positiveScaleParameter a ha : ℂ) * (x : ℂ) ^ 2 =
        -(a : ℂ) * (x : ℂ) ^ 2 := by
    rw [positiveScaleParameter_coe]
    field_simp [Real.pi_ne_zero]
    rw [Complex.I_sq]
    ring
  rw [hexponent]

/-- The paper-normalized odd Gaussian at a positive imaginary parameter is
`x exp (-a x²)`. -/
@[simp]
theorem oddGaussian_positiveScaleParameter (a : ℝ) (ha : 0 < a) :
    oddGaussian (positiveScaleParameter a ha) = monomialGaussian 1 a ha := by
  ext x
  rw [oddGaussian_apply, monomialGaussian_apply, pow_one]
  have hexponent :
      2 * (Real.pi : ℂ) * Complex.I * (positiveScaleParameter a ha : ℂ) * (x : ℂ) ^ 2 =
        -(a : ℂ) * (x : ℂ) ^ 2 := by
    rw [positiveScaleParameter_coe]
    field_simp [Real.pi_ne_zero]
    rw [Complex.I_sq]
    ring
  rw [hexponent]

end Gaussian

/-- A weight-one-half Fricke series produces an even atomic Fourier eigendistribution. -/
theorem realAutomorphicSeries_fourier_eigen {theta : ℝ} (htheta : 0 < theta)
    (w : FourierEigenvalue) (f : AutomorphicSeries (1 / 2) theta w.value) :
    𝓕 (EvenAtomicData.toTemperedDistribution htheta.le f.1) =
      w.value • EvenAtomicData.toTemperedDistribution htheta.le f.1 := by
  let T := EvenAtomicData.toTemperedDistribution htheta.le f.1
  let D := 𝓕 T - w.value • T
  have hT_even : temperedReflectionCLM T = T := by
    exact EvenAtomicData.temperedReflection_toTemperedDistribution htheta.le f.1
  have hFT_even : temperedReflectionCLM (𝓕 T) = 𝓕 T := by
    rw [temperedReflection_fourier, hT_even]
  have hD_even : temperedReflectionCLM D = D := by
    dsimp only [D]
    rw [map_sub, map_smul, hFT_even, hT_even]
  have hD_zero : D = 0 := by
    apply Gaussian.evenGaussian_totality D hD_even
    intro a ha
    let z := Gaussian.positiveScaleParameter a ha
    have hfricke := AutomorphicSeries.fricke f z
    change ShiftedQSeries.sum f.1 theta (W4 z : ℂ) =
      w.value * rightHalfPower (upperToRightHalfPlane z) (1 / 2) *
        ShiftedQSeries.sum f.1 theta (z : ℂ) at hfricke
    have hpow :
        rightHalfPower (upperToRightHalfPlane z) (-(1 / 2 : ℝ)) *
          rightHalfPower (upperToRightHalfPlane z) (1 / 2) = 1 := by
      rw [← rightHalfPower_add (upperToRightHalfPlane_mem z),
        show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, rightHalfPower_zero]
    rw [← Gaussian.gaussian_positiveScaleParameter a ha]
    change (𝓕 T) (Gaussian.gaussian z) -
      w.value * T (Gaussian.gaussian z) = 0
    rw [TemperedDistribution.fourier_apply, Gaussian.fourier_gaussian,
      map_smul, smul_eq_mul, evenAtomic_gaussian_pairing,
      evenAtomic_gaussian_pairing]
    change rightHalfPower (upperToRightHalfPlane z) (-(1 / 2 : ℝ)) *
        (2 * ShiftedQSeries.sum f.1 theta (W4 z : ℂ)) -
      w.value * (2 * ShiftedQSeries.sum f.1 theta (z : ℂ)) = 0
    rw [hfricke]
    rw [show
      rightHalfPower (upperToRightHalfPlane z) (-(1 / 2 : ℝ)) *
          (2 * (w.value * rightHalfPower (upperToRightHalfPlane z) (1 / 2) *
            ShiftedQSeries.sum f.1 theta (z : ℂ))) -
        w.value * (2 * ShiftedQSeries.sum f.1 theta (z : ℂ)) =
      2 * w.value *
        (rightHalfPower (upperToRightHalfPlane z) (-(1 / 2 : ℝ)) *
          rightHalfPower (upperToRightHalfPlane z) (1 / 2) - 1) *
        ShiftedQSeries.sum f.1 theta (z : ℂ) by ring,
      hpow]
    ring
  change 𝓕 T = w.value • T
  exact sub_eq_zero.mp hD_zero

/-- A weight-three-halves Fricke series, after removing its radius weight, produces an odd atomic
Fourier eigendistribution.  The Fricke parameter is `I * w`, so the `-I` in the odd Gaussian
Fourier transform leaves the eigenvalue exactly `w`. -/
theorem imaginaryAutomorphicSeries_fourier_eigen {theta : ℝ} (htheta : 0 < theta)
    (w : FourierEigenvalue)
    (f : AutomorphicSeries (3 / 2) theta (Complex.I * w.value)) :
    𝓕 (OddAtomicData.toTemperedDistribution htheta.le
        (OddAtomicData.radiusUnweighted htheta f.1)) =
      w.value • OddAtomicData.toTemperedDistribution htheta.le
        (OddAtomicData.radiusUnweighted htheta f.1) := by
  let a := OddAtomicData.radiusUnweighted htheta f.1
  let T := OddAtomicData.toTemperedDistribution htheta.le a
  let D := 𝓕 T - w.value • T
  have hT_odd : temperedReflectionCLM T = -T := by
    exact OddAtomicData.temperedReflection_toTemperedDistribution htheta.le a
  have hFT_odd : temperedReflectionCLM (𝓕 T) = -(𝓕 T) := by
    rw [temperedReflection_fourier, hT_odd]
    exact map_neg (FourierTransform.fourierCLM ℂ (TemperedDistribution ℝ ℂ)) T
  have hD_odd : temperedReflectionCLM D = -D := by
    dsimp only [D]
    rw [map_sub, map_smul, hFT_odd, hT_odd]
    module
  have hD_zero : D = 0 := by
    apply Gaussian.oddGaussian_totality D hD_odd
    intro scale hscale
    let z := Gaussian.positiveScaleParameter scale hscale
    have hfricke := AutomorphicSeries.fricke f z
    change ShiftedQSeries.sum f.1 theta (W4 z : ℂ) =
      (Complex.I * w.value) *
        rightHalfPower (upperToRightHalfPlane z) (3 / 2) *
        ShiftedQSeries.sum f.1 theta (z : ℂ) at hfricke
    have hpow :
        rightHalfPower (upperToRightHalfPlane z) (-(3 / 2 : ℝ)) *
          rightHalfPower (upperToRightHalfPlane z) (3 / 2) = 1 := by
      rw [← rightHalfPower_add (upperToRightHalfPlane_mem z),
        show -(3 / 2 : ℝ) + 3 / 2 = 0 by norm_num, rightHalfPower_zero]
    have hI : (-Complex.I) * Complex.I = 1 := by
      rw [neg_mul, Complex.I_mul_I, neg_neg]
    rw [← Gaussian.oddGaussian_positiveScaleParameter scale hscale]
    change (𝓕 T) (Gaussian.oddGaussian z) -
      w.value * T (Gaussian.oddGaussian z) = 0
    rw [TemperedDistribution.fourier_apply, Gaussian.fourier_oddGaussian,
      map_smul, smul_eq_mul, oddAtomic_oddGaussian_pairing,
      oddAtomic_oddGaussian_pairing]
    change ((-Complex.I) *
          rightHalfPower (upperToRightHalfPlane z) (-(3 / 2 : ℝ))) *
        (2 * ShiftedQSeries.sum
          (OddAtomicData.radiusWeighted htheta.le a) theta (W4 z : ℂ)) -
      w.value * (2 * ShiftedQSeries.sum
        (OddAtomicData.radiusWeighted htheta.le a) theta (z : ℂ)) = 0
    rw [show OddAtomicData.radiusWeighted htheta.le a = f.1 by
      exact OddAtomicData.radiusWeighted_radiusUnweighted htheta f.1,
      hfricke]
    rw [show
      ((-Complex.I) *
          rightHalfPower (upperToRightHalfPlane z) (-(3 / 2 : ℝ))) *
          (2 * ((Complex.I * w.value) *
            rightHalfPower (upperToRightHalfPlane z) (3 / 2) *
            ShiftedQSeries.sum f.1 theta (z : ℂ))) -
        w.value * (2 * ShiftedQSeries.sum f.1 theta (z : ℂ)) =
      ((-Complex.I) * Complex.I) *
          (rightHalfPower (upperToRightHalfPlane z) (-(3 / 2 : ℝ)) *
            rightHalfPower (upperToRightHalfPlane z) (3 / 2)) *
          (w.value * (2 * ShiftedQSeries.sum f.1 theta (z : ℂ))) -
        w.value * (2 * ShiftedQSeries.sum f.1 theta (z : ℂ)) by ring,
      hpow, hI]
    ring
  change 𝓕 T = w.value • T
  exact sub_eq_zero.mp hD_zero

/-! ### Inverse linear maps -/

/-- The even physical atomic data attached to a weight-one-half automorphic series. -/
def realAutomorphicSeriesPhysicalLM {theta : ℝ} (w : FourierEigenvalue) :
    AutomorphicSeries (1 / 2) theta w.value →ₗ[ℂ] ShiftedAtomicData theta :=
  ShiftedAtomicData.ofEven.comp
    (automorphicSeriesSubmodule (1 / 2) theta w.value).subtype

@[simp]
theorem realAutomorphicSeriesPhysicalLM_apply {theta : ℝ} (w : FourierEigenvalue)
    (f : AutomorphicSeries (1 / 2) theta w.value) :
    realAutomorphicSeriesPhysicalLM w f = ShiftedAtomicData.ofEven f.1 :=
  rfl

/-- The odd physical atomic data attached to a weight-three-halves automorphic series, after
removing the shifted-radius weight from its coefficients. -/
def imaginaryAutomorphicSeriesPhysicalLM {theta : ℝ} (htheta : 0 < theta)
    (w : FourierEigenvalue) :
    AutomorphicSeries (3 / 2) theta (Complex.I * w.value) →ₗ[ℂ]
      ShiftedAtomicData theta :=
  ShiftedAtomicData.ofOdd.comp
    ((OddAtomicData.radiusUnweighted htheta).comp
      (automorphicSeriesSubmodule (3 / 2) theta (Complex.I * w.value)).subtype)

@[simp]
theorem imaginaryAutomorphicSeriesPhysicalLM_apply {theta : ℝ} (htheta : 0 < theta)
    (w : FourierEigenvalue)
    (f : AutomorphicSeries (3 / 2) theta (Complex.I * w.value)) :
    imaginaryAutomorphicSeriesPhysicalLM htheta w f =
      ShiftedAtomicData.ofOdd (OddAtomicData.radiusUnweighted htheta f.1) :=
  rfl

/-- The physical/spectral pair attached to a real-sector automorphic series. -/
def realAutomorphicSeriesPairLM {theta : ℝ} (w : FourierEigenvalue) :
    AutomorphicSeries (1 / 2) theta w.value →ₗ[ℂ]
      ShiftedAtomicData theta × ShiftedAtomicData theta :=
  let physical := realAutomorphicSeriesPhysicalLM (theta := theta) w
  physical.prod (w.value • physical)

@[simp]
theorem realAutomorphicSeriesPairLM_apply {theta : ℝ} (w : FourierEigenvalue)
    (f : AutomorphicSeries (1 / 2) theta w.value) :
    realAutomorphicSeriesPairLM w f =
      (ShiftedAtomicData.ofEven f.1, w.value • ShiftedAtomicData.ofEven f.1) :=
  rfl

/-- The physical/spectral pair attached to an imaginary-sector automorphic series. -/
def imaginaryAutomorphicSeriesPairLM {theta : ℝ} (htheta : 0 < theta)
    (w : FourierEigenvalue) :
    AutomorphicSeries (3 / 2) theta (Complex.I * w.value) →ₗ[ℂ]
      ShiftedAtomicData theta × ShiftedAtomicData theta :=
  let physical := imaginaryAutomorphicSeriesPhysicalLM htheta w
  physical.prod (w.value • physical)

@[simp]
theorem imaginaryAutomorphicSeriesPairLM_apply {theta : ℝ} (htheta : 0 < theta)
    (w : FourierEigenvalue)
    (f : AutomorphicSeries (3 / 2) theta (Complex.I * w.value)) :
    imaginaryAutomorphicSeriesPairLM htheta w f =
      (ShiftedAtomicData.ofOdd (OddAtomicData.radiusUnweighted htheta f.1),
        w.value • ShiftedAtomicData.ofOdd (OddAtomicData.radiusUnweighted htheta f.1)) :=
  rfl

/-- A real-sector automorphic series determines an admissible Meyer pair. -/
def realAutomorphicSeriesToMeyerSpace {theta : ℝ} (htheta : 0 < theta)
    (w : FourierEigenvalue) :
    AutomorphicSeries (1 / 2) theta w.value →ₗ[ℂ] MeyerSpace theta htheta.le :=
  (realAutomorphicSeriesPairLM w).codRestrict (MeyerSpace theta htheta.le) fun f ↦ by
    rw [mem_meyerSpace_iff]
    change 𝓕 (EvenAtomicData.toTemperedDistribution htheta.le f.1) =
      ShiftedAtomicData.toTemperedDistribution htheta.le
        (w.value • ShiftedAtomicData.ofEven f.1)
    rw [ShiftedAtomicData.toTemperedDistribution_smul]
    exact realAutomorphicSeries_fourier_eigen htheta w f

@[simp]
theorem realAutomorphicSeriesToMeyerSpace_apply_coe {theta : ℝ} (htheta : 0 < theta)
    (w : FourierEigenvalue) (f : AutomorphicSeries (1 / 2) theta w.value) :
    ((realAutomorphicSeriesToMeyerSpace htheta w f : MeyerSpace theta htheta.le) :
        ShiftedAtomicData theta × ShiftedAtomicData theta) =
      (ShiftedAtomicData.ofEven f.1, w.value • ShiftedAtomicData.ofEven f.1) :=
  rfl

/-- An imaginary-sector automorphic series determines an admissible Meyer pair. -/
def imaginaryAutomorphicSeriesToMeyerSpace {theta : ℝ} (htheta : 0 < theta)
    (w : FourierEigenvalue) :
    AutomorphicSeries (3 / 2) theta (Complex.I * w.value) →ₗ[ℂ]
      MeyerSpace theta htheta.le :=
  (imaginaryAutomorphicSeriesPairLM htheta w).codRestrict
      (MeyerSpace theta htheta.le) fun f ↦ by
    rw [mem_meyerSpace_iff]
    change 𝓕 (OddAtomicData.toTemperedDistribution htheta.le
        (OddAtomicData.radiusUnweighted htheta f.1)) =
      ShiftedAtomicData.toTemperedDistribution htheta.le
        (w.value • ShiftedAtomicData.ofOdd
          (OddAtomicData.radiusUnweighted htheta f.1))
    rw [ShiftedAtomicData.toTemperedDistribution_smul]
    exact imaginaryAutomorphicSeries_fourier_eigen htheta w f

@[simp]
theorem imaginaryAutomorphicSeriesToMeyerSpace_apply_coe {theta : ℝ}
    (htheta : 0 < theta) (w : FourierEigenvalue)
    (f : AutomorphicSeries (3 / 2) theta (Complex.I * w.value)) :
    ((imaginaryAutomorphicSeriesToMeyerSpace htheta w f : MeyerSpace theta htheta.le) :
        ShiftedAtomicData theta × ShiftedAtomicData theta) =
      (ShiftedAtomicData.ofOdd (OddAtomicData.radiusUnweighted htheta f.1),
        w.value • ShiftedAtomicData.ofOdd (OddAtomicData.radiusUnweighted htheta f.1)) :=
  rfl

theorem realAutomorphicSeriesToMeyerSpace_mem_sector {theta : ℝ}
    (htheta : 0 < theta) (w : FourierEigenvalue)
    (hw : w = .one ∨ w = .negOne)
    (f : AutomorphicSeries (1 / 2) theta w.value) :
    realAutomorphicSeriesToMeyerSpace htheta w f ∈ MeyerSector htheta.le w := by
  rw [mem_meyerSector_iff]
  apply Subtype.ext
  change
    (w.value • ShiftedAtomicData.ofEven f.1,
        ShiftedAtomicData.reflect (ShiftedAtomicData.ofEven f.1)) =
      w.value •
        (ShiftedAtomicData.ofEven f.1,
          w.value • ShiftedAtomicData.ofEven f.1)
  rw [ShiftedAtomicData.reflect_ofEven]
  rcases hw with rfl | rfl <;> ext <;> simp

theorem imaginaryAutomorphicSeriesToMeyerSpace_mem_sector {theta : ℝ}
    (htheta : 0 < theta) (w : FourierEigenvalue)
    (hw : w = .I ∨ w = .negI)
    (f : AutomorphicSeries (3 / 2) theta (Complex.I * w.value)) :
    imaginaryAutomorphicSeriesToMeyerSpace htheta w f ∈ MeyerSector htheta.le w := by
  rw [mem_meyerSector_iff]
  apply Subtype.ext
  let a := OddAtomicData.radiusUnweighted htheta f.1
  change
    (w.value • ShiftedAtomicData.ofOdd a,
        ShiftedAtomicData.reflect (ShiftedAtomicData.ofOdd a)) =
      w.value •
        (ShiftedAtomicData.ofOdd a, w.value • ShiftedAtomicData.ofOdd a)
  rw [ShiftedAtomicData.reflect_ofOdd]
  rcases hw with rfl | rfl <;> ext <;> simp
  all_goals rw [← mul_assoc, Complex.I_mul_I]
  all_goals simp

/-- Inverse coefficient map from weight-one-half automorphic series to a real Fourier sector. -/
def realAutomorphicSeriesToSector {theta : ℝ} (htheta : 0 < theta)
    (w : FourierEigenvalue) (hw : w = .one ∨ w = .negOne) :
    AutomorphicSeries (1 / 2) theta w.value →ₗ[ℂ] MeyerSector htheta.le w :=
  (realAutomorphicSeriesToMeyerSpace htheta w).codRestrict
    (MeyerSector htheta.le w)
    (realAutomorphicSeriesToMeyerSpace_mem_sector htheta w hw)

@[simp]
theorem realAutomorphicSeriesToSector_apply_physical {theta : ℝ}
    (htheta : 0 < theta) (w : FourierEigenvalue)
    (hw : w = .one ∨ w = .negOne)
    (f : AutomorphicSeries (1 / 2) theta w.value) :
    (realAutomorphicSeriesToSector htheta w hw f).1.1.1 =
      ShiftedAtomicData.ofEven f.1 :=
  rfl

/-- Inverse coefficient map from weight-three-halves automorphic series to an imaginary Fourier
sector. -/
def imaginaryAutomorphicSeriesToSector {theta : ℝ} (htheta : 0 < theta)
    (w : FourierEigenvalue) (hw : w = .I ∨ w = .negI) :
    AutomorphicSeries (3 / 2) theta (Complex.I * w.value) →ₗ[ℂ]
      MeyerSector htheta.le w :=
  (imaginaryAutomorphicSeriesToMeyerSpace htheta w).codRestrict
    (MeyerSector htheta.le w)
    (imaginaryAutomorphicSeriesToMeyerSpace_mem_sector htheta w hw)

@[simp]
theorem imaginaryAutomorphicSeriesToSector_apply_physical {theta : ℝ}
    (htheta : 0 < theta) (w : FourierEigenvalue)
    (hw : w = .I ∨ w = .negI)
    (f : AutomorphicSeries (3 / 2) theta (Complex.I * w.value)) :
    (imaginaryAutomorphicSeriesToSector htheta w hw f).1.1.1 =
      ShiftedAtomicData.ofOdd (OddAtomicData.radiusUnweighted htheta f.1) :=
  rfl

@[simp]
theorem realSectorToAutomorphicSeries_realAutomorphicSeriesToSector
    {theta : ℝ} (htheta : 0 < theta) (w : FourierEigenvalue)
    (hw : w = .one ∨ w = .negOne)
    (f : AutomorphicSeries (1 / 2) theta w.value) :
    realSectorToAutomorphicSeries htheta w hw
        (realAutomorphicSeriesToSector htheta w hw f) = f := by
  apply AutomorphicSeries.ext
  intro n
  rfl

@[simp]
theorem realAutomorphicSeriesToSector_realSectorToAutomorphicSeries
    {theta : ℝ} (htheta : 0 < theta) (w : FourierEigenvalue)
    (hw : w = .one ∨ w = .negOne) (x : MeyerSector htheta.le w) :
    realAutomorphicSeriesToSector htheta w hw
        (realSectorToAutomorphicSeries htheta w hw x) = x := by
  apply realSectorToAutomorphicSeries_injective htheta w hw
  exact realSectorToAutomorphicSeries_realAutomorphicSeriesToSector htheta w hw
    (realSectorToAutomorphicSeries htheta w hw x)

@[simp]
theorem imaginarySectorToAutomorphicSeries_imaginaryAutomorphicSeriesToSector
    {theta : ℝ} (htheta : 0 < theta) (w : FourierEigenvalue)
    (hw : w = .I ∨ w = .negI)
    (f : AutomorphicSeries (3 / 2) theta (Complex.I * w.value)) :
    imaginarySectorToAutomorphicSeries htheta w hw
        (imaginaryAutomorphicSeriesToSector htheta w hw f) = f := by
  apply AutomorphicSeries.ext
  intro n
  have hcoeff := OddAtomicData.radiusWeighted_radiusUnweighted htheta f.1
  exact congrArg (fun a : PolynomialGrowthSequence ↦ a.val n) hcoeff

@[simp]
theorem imaginaryAutomorphicSeriesToSector_imaginarySectorToAutomorphicSeries
    {theta : ℝ} (htheta : 0 < theta) (w : FourierEigenvalue)
    (hw : w = .I ∨ w = .negI) (x : MeyerSector htheta.le w) :
    imaginaryAutomorphicSeriesToSector htheta w hw
        (imaginarySectorToAutomorphicSeries htheta w hw x) = x := by
  apply imaginarySectorToAutomorphicSeries_injective htheta w hw
  exact imaginarySectorToAutomorphicSeries_imaginaryAutomorphicSeriesToSector
    htheta w hw (imaginarySectorToAutomorphicSeries htheta w hw x)

/-- The real-sector coefficient correspondence as a linear equivalence. -/
def realSectorAutomorphicSeriesEquiv {theta : ℝ} (htheta : 0 < theta)
    (w : FourierEigenvalue) (hw : w = .one ∨ w = .negOne) :
    MeyerSector htheta.le w ≃ₗ[ℂ] AutomorphicSeries (1 / 2) theta w.value :=
  LinearEquiv.mk (realSectorToAutomorphicSeries htheta w hw)
    (realAutomorphicSeriesToSector htheta w hw)
    (realAutomorphicSeriesToSector_realSectorToAutomorphicSeries htheta w hw)
    (realSectorToAutomorphicSeries_realAutomorphicSeriesToSector htheta w hw)

/-- The imaginary-sector radius-weighted coefficient correspondence as a linear equivalence. -/
def imaginarySectorAutomorphicSeriesEquiv {theta : ℝ} (htheta : 0 < theta)
    (w : FourierEigenvalue) (hw : w = .I ∨ w = .negI) :
    MeyerSector htheta.le w ≃ₗ[ℂ]
      AutomorphicSeries (3 / 2) theta (Complex.I * w.value) :=
  LinearEquiv.mk (imaginarySectorToAutomorphicSeries htheta w hw)
    (imaginaryAutomorphicSeriesToSector htheta w hw)
    (imaginaryAutomorphicSeriesToSector_imaginarySectorToAutomorphicSeries htheta w hw)
    (imaginarySectorToAutomorphicSeries_imaginaryAutomorphicSeriesToSector htheta w hw)

/-! ### The four explicit sector equivalences -/

/-- The odd Gaussian normalization sends the `i` Fourier sector to Fricke sign `-1`. -/
@[simp]
theorem imaginaryFrickeParameter_I :
    Complex.I * FourierEigenvalue.I.value = -1 := by
  rw [FourierEigenvalue.value, Complex.I_mul_I]

/-- The odd Gaussian normalization sends the `-i` Fourier sector to Fricke sign `+1`. -/
@[simp]
theorem imaginaryFrickeParameter_negI :
    Complex.I * FourierEigenvalue.negI.value = 1 := by
  rw [FourierEigenvalue.value, mul_neg, Complex.I_mul_I, neg_neg]

/-- The Fourier-eigenvalue `1` sector is the weight-one-half, Fricke-sign `1` series space. -/
def oneSectorAutomorphicSeriesEquiv {theta : ℝ} (htheta : 0 < theta) :
    MeyerSector htheta.le .one ≃ₗ[ℂ] AutomorphicSeries (1 / 2) theta 1 :=
  realSectorAutomorphicSeriesEquiv htheta .one (Or.inl rfl)

/-- The Fourier-eigenvalue `-1` sector is the weight-one-half, Fricke-sign `-1` series space. -/
def negOneSectorAutomorphicSeriesEquiv {theta : ℝ} (htheta : 0 < theta) :
    MeyerSector htheta.le .negOne ≃ₗ[ℂ] AutomorphicSeries (1 / 2) theta (-1) :=
  realSectorAutomorphicSeriesEquiv htheta .negOne (Or.inr rfl)

/-- The Fourier-eigenvalue `i` sector is the weight-three-halves, Fricke-sign `-1` series space. -/
def iSectorAutomorphicSeriesEquiv {theta : ℝ} (htheta : 0 < theta) :
    MeyerSector htheta.le .I ≃ₗ[ℂ] AutomorphicSeries (3 / 2) theta (-1) :=
  (imaginarySectorAutomorphicSeriesEquiv htheta .I (Or.inl rfl)).trans
    (LinearEquiv.ofEq
      (automorphicSeriesSubmodule (3 / 2) theta
        (Complex.I * FourierEigenvalue.I.value))
      (automorphicSeriesSubmodule (3 / 2) theta (-1)) (by
        rw [imaginaryFrickeParameter_I]))

/-- The Fourier-eigenvalue `-i` sector is the weight-three-halves, Fricke-sign `1` series space. -/
def negISectorAutomorphicSeriesEquiv {theta : ℝ} (htheta : 0 < theta) :
    MeyerSector htheta.le .negI ≃ₗ[ℂ] AutomorphicSeries (3 / 2) theta 1 :=
  (imaginarySectorAutomorphicSeriesEquiv htheta .negI (Or.inr rfl)).trans
    (LinearEquiv.ofEq
      (automorphicSeriesSubmodule (3 / 2) theta
        (Complex.I * FourierEigenvalue.negI.value))
      (automorphicSeriesSubmodule (3 / 2) theta 1) (by
        rw [imaginaryFrickeParameter_negI]))

end


end MeyerProblem
