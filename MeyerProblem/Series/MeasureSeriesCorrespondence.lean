import MeyerProblem.Atomic.SectorCoefficients
import MeyerProblem.Atomic.ShiftedGrowth
import MeyerProblem.Gaussian.Fourier
import MeyerProblem.Series.AutomorphicSeries

/-!
# Atomic Fourier sectors and shifted automorphic series

This file establishes the coefficient and Gaussian-pairing maps in both parity cases.  Gaussian
totality is used later to prove that the injective maps constructed here are surjective.
-/

namespace MeyerProblem

noncomputable section

open Complex
open scoped FourierTransform

namespace OddAtomicData

variable {theta : ℝ}

/-- Multiply odd atom coefficients by their positive shifted radius. -/
def radiusWeighted (htheta : 0 ≤ theta) :
    OddAtomicData theta →ₗ[ℂ] PolynomialGrowthSequence where
  toFun a := ⟨fun n ↦ a.val n * (shiftedRadius theta n : ℂ),
    a.growth.mul_shiftedRadius htheta⟩
  map_add' a b := by
    apply Subtype.ext
    funext n
    change (a.val n + b.val n) * (shiftedRadius theta n : ℂ) =
      a.val n * (shiftedRadius theta n : ℂ) +
        b.val n * (shiftedRadius theta n : ℂ)
    ring_nf
  map_smul' c a := by
    apply Subtype.ext
    funext n
    change (c * a.val n) * (shiftedRadius theta n : ℂ) =
      c * (a.val n * (shiftedRadius theta n : ℂ))
    ring_nf

@[simp]
theorem radiusWeighted_apply (htheta : 0 ≤ theta) (a : OddAtomicData theta) (n : ℕ) :
    (radiusWeighted htheta a).val n = a.val n * (shiftedRadius theta n : ℂ) :=
  rfl

theorem radiusWeighted_injective (htheta : 0 < theta) :
    Function.Injective (radiusWeighted htheta.le :
      OddAtomicData theta → PolynomialGrowthSequence) := by
  intro a b hab
  apply Subtype.ext
  funext n
  have hn := congrArg (fun c : PolynomialGrowthSequence ↦ c.val n) hab
  exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (shiftedRadius_ne_zero htheta n)) hn

/-- Divide polynomially growing series coefficients by the shifted radius. -/
def radiusUnweighted (htheta : 0 < theta) :
    PolynomialGrowthSequence →ₗ[ℂ] OddAtomicData theta where
  toFun a := ⟨fun n ↦ a.val n / (shiftedRadius theta n : ℂ),
    a.growth.div_shiftedRadius htheta⟩
  map_add' a b := by
    apply Subtype.ext
    funext n
    change (a.val n + b.val n) / (shiftedRadius theta n : ℂ) =
      a.val n / (shiftedRadius theta n : ℂ) +
        b.val n / (shiftedRadius theta n : ℂ)
    exact add_div _ _ _
  map_smul' c a := by
    apply Subtype.ext
    funext n
    change (c * a.val n) / (shiftedRadius theta n : ℂ) =
      c * (a.val n / (shiftedRadius theta n : ℂ))
    exact mul_div_assoc _ _ _

@[simp]
theorem radiusUnweighted_apply (htheta : 0 < theta)
    (a : PolynomialGrowthSequence) (n : ℕ) :
    (radiusUnweighted htheta a).val n =
      a.val n / (shiftedRadius theta n : ℂ) :=
  rfl

@[simp]
theorem radiusWeighted_radiusUnweighted (htheta : 0 < theta)
    (a : PolynomialGrowthSequence) :
    radiusWeighted htheta.le (radiusUnweighted htheta a) = a := by
  apply Subtype.ext
  funext n
  simp only [radiusWeighted_apply, radiusUnweighted_apply]
  exact div_mul_cancel₀ _
    (Complex.ofReal_ne_zero.mpr (shiftedRadius_ne_zero htheta n))

@[simp]
theorem radiusUnweighted_radiusWeighted (htheta : 0 < theta)
    (a : OddAtomicData theta) :
    radiusUnweighted htheta (radiusWeighted htheta.le a) = a := by
  apply Subtype.ext
  funext n
  simp only [radiusWeighted_apply, radiusUnweighted_apply]
  exact mul_div_cancel_right₀ _
    (Complex.ofReal_ne_zero.mpr (shiftedRadius_ne_zero htheta n))

/-- Weighting by the radius is a linear equivalence for positive shift. -/
def radiusWeightEquiv (htheta : 0 < theta) :
    OddAtomicData theta ≃ₗ[ℂ] PolynomialGrowthSequence where
  toLinearMap := radiusWeighted htheta.le
  invFun := radiusUnweighted htheta
  left_inv := radiusUnweighted_radiusWeighted htheta
  right_inv := radiusWeighted_radiusUnweighted htheta

end OddAtomicData

/-- Pairing an even shifted atomic distribution with the even Gaussian is twice its shifted
q-series. -/
theorem evenAtomic_gaussian_pairing {theta : ℝ} (htheta : 0 ≤ theta)
    (a : EvenAtomicData theta) (z : UpperHalfPlane) :
    EvenAtomicData.toTemperedDistribution htheta a (Gaussian.gaussian z) =
      2 * ShiftedQSeries.sum a theta (z : ℂ) := by
  rw [EvenAtomicData.toTemperedDistribution_apply, ShiftedQSeries.sum, ← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold ShiftedQSeries.term
  rw [Gaussian.gaussian_neg_apply, Gaussian.gaussian_apply]
  rw [show ((shiftedRadius theta n : ℝ) : ℂ) ^ 2 =
      (((n : ℝ) + theta : ℝ) : ℂ) by
        rw [← ofReal_pow, shiftedRadius_sq htheta, ofReal_add, ofReal_natCast]]
  push_cast
  ring_nf

/-- Pairing an odd shifted atomic distribution with the odd Gaussian is twice the shifted
q-series after multiplying its coefficients by the shifted radius. -/
theorem oddAtomic_oddGaussian_pairing {theta : ℝ} (htheta : 0 ≤ theta)
    (a : OddAtomicData theta) (z : UpperHalfPlane) :
    OddAtomicData.toTemperedDistribution htheta a (Gaussian.oddGaussian z) =
      2 * ShiftedQSeries.sum (OddAtomicData.radiusWeighted htheta a) theta (z : ℂ) := by
  rw [OddAtomicData.toTemperedDistribution_apply, ShiftedQSeries.sum, ← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold ShiftedQSeries.term
  rw [Gaussian.oddGaussian_neg_apply, Gaussian.oddGaussian_apply]
  rw [show ((shiftedRadius theta n : ℝ) : ℂ) ^ 2 =
      (((n : ℝ) + theta : ℝ) : ℂ) by
        rw [← ofReal_pow, shiftedRadius_sq htheta, ofReal_add, ofReal_natCast]]
  simp only [OddAtomicData.radiusWeighted_apply]
  push_cast
  ring_nf

/-- The physical atomic distribution of a sector element is a Fourier eigendistribution. -/
theorem meyerSector_fourier_physical {theta : ℝ} (htheta : 0 ≤ theta)
    (w : FourierEigenvalue) (x : MeyerSector htheta w) :
    𝓕 (ShiftedAtomicData.toTemperedDistribution htheta x.1.1.1) =
      w.value • ShiftedAtomicData.toTemperedDistribution htheta x.1.1.1 := by
  have hsector := (mem_meyerSector_iff htheta).mp x.property
  have hspectral : x.1.1.2 = w.value • x.1.1.1 := by
    simpa using congrArg (fun y : MeyerSpace theta htheta ↦ y.1.1) hsector
  calc
    𝓕 (ShiftedAtomicData.toTemperedDistribution htheta x.1.1.1) =
        ShiftedAtomicData.toTemperedDistribution htheta x.1.1.2 :=
      MeyerSpace.fourier_physical_eq_spectral htheta x.1
    _ = w.value • ShiftedAtomicData.toTemperedDistribution htheta x.1.1.1 := by
      rw [hspectral, ShiftedAtomicData.toTemperedDistribution_smul]

theorem physical_eq_ofEven_of_real_sector {theta : ℝ} (htheta : 0 ≤ theta)
    (w : FourierEigenvalue) (hw : w = .one ∨ w = .negOne)
    (x : MeyerSector htheta w) :
    x.1.1.1 = ShiftedAtomicData.ofEven (realSectorCoefficientLM htheta w x) := by
  have hp := reflect_physical_eq_self_of_real_sector htheta hw x.property
  have hsides := (ShiftedAtomicData.reflect_eq_self_iff x.1.1.1).mp hp
  apply Prod.ext
  · rfl
  · exact hsides.symm

theorem physical_eq_ofOdd_of_imaginary_sector {theta : ℝ} (htheta : 0 ≤ theta)
    (w : FourierEigenvalue) (hw : w = .I ∨ w = .negI)
    (x : MeyerSector htheta w) :
    x.1.1.1 = ShiftedAtomicData.ofOdd (imaginarySectorCoefficientLM htheta w x) := by
  have hp := reflect_physical_eq_neg_of_imaginary_sector htheta hw x.property
  have hsides := (ShiftedAtomicData.reflect_eq_neg_iff x.1.1.1).mp hp
  apply Prod.ext
  · rfl
  · exact hsides

/-- Even-sector coefficients satisfy the weight-one-half Fricke equation. -/
theorem realSector_frickeCondition {theta : ℝ} (htheta : 0 < theta)
    (w : FourierEigenvalue) (hw : w = .one ∨ w = .negOne)
    (x : MeyerSector htheta.le w) :
    AutomorphicSeriesFrickeCondition (1 / 2) theta w.value
      (realSectorCoefficientLM htheta.le w x) := by
  intro z
  let a := realSectorCoefficientLM htheta.le w x
  let T := EvenAtomicData.toTemperedDistribution htheta.le a
  have hdata := physical_eq_ofEven_of_real_sector htheta.le w hw x
  have heigen : 𝓕 T = w.value • T := by
    simpa only [T, a, EvenAtomicData.toTemperedDistribution, LinearMap.coe_comp,
      Function.comp_apply, ← hdata] using meyerSector_fourier_physical htheta.le w x
  have heval := congrArg (fun S : TemperedDistribution ℝ ℂ ↦ S (Gaussian.gaussian z)) heigen
  rw [TemperedDistribution.fourier_apply, Gaussian.fourier_gaussian,
    map_smul, smul_apply, smul_eq_mul, evenAtomic_gaussian_pairing,
    evenAtomic_gaussian_pairing] at heval
  change rightHalfPower (upperToRightHalfPlane z) (-(1 / 2 : ℝ)) *
      (2 * ShiftedQSeries.sum a theta (W4 z : ℂ)) =
        w.value * (2 * ShiftedQSeries.sum a theta (z : ℂ)) at heval
  change ShiftedQSeries.sum a theta (W4 z : ℂ) =
    w.value * rightHalfPower (upperToRightHalfPlane z) (1 / 2) *
      ShiftedQSeries.sum a theta (z : ℂ)
  apply mul_left_cancel₀
    (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0)
      (rightHalfPower_ne_zero (upperToRightHalfPlane_mem z) (-(1 / 2 : ℝ))))
  rw [show (2 : ℂ) * rightHalfPower (upperToRightHalfPlane z) (-(1 / 2 : ℝ)) *
      ShiftedQSeries.sum a theta (W4 z : ℂ) =
      rightHalfPower (upperToRightHalfPlane z) (-(1 / 2 : ℝ)) *
        (2 * ShiftedQSeries.sum a theta (W4 z : ℂ)) by ring_nf,
    heval]
  have hpow :
      rightHalfPower (upperToRightHalfPlane z) (-(1 / 2 : ℝ)) *
        rightHalfPower (upperToRightHalfPlane z) (1 / 2) = 1 := by
    rw [← rightHalfPower_add (upperToRightHalfPlane_mem z),
      show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, rightHalfPower_zero]
  rw [show
      2 * rightHalfPower (upperToRightHalfPlane z) (-(1 / 2 : ℝ)) *
          (w.value * rightHalfPower (upperToRightHalfPlane z) (1 / 2) *
            ShiftedQSeries.sum a theta (z : ℂ)) =
        (rightHalfPower (upperToRightHalfPlane z) (-(1 / 2 : ℝ)) *
          rightHalfPower (upperToRightHalfPlane z) (1 / 2)) *
            (w.value * (2 * ShiftedQSeries.sum a theta (z : ℂ))) by ring_nf,
    hpow, one_mul]

/-- Odd-sector radius-weighted coefficients satisfy the weight-three-halves Fricke equation. -/
theorem imaginarySector_frickeCondition {theta : ℝ} (htheta : 0 < theta)
    (w : FourierEigenvalue) (hw : w = .I ∨ w = .negI)
    (x : MeyerSector htheta.le w) :
    AutomorphicSeriesFrickeCondition (3 / 2) theta (Complex.I * w.value)
      (OddAtomicData.radiusWeighted htheta.le
        (imaginarySectorCoefficientLM htheta.le w x)) := by
  intro z
  let a := imaginarySectorCoefficientLM htheta.le w x
  let b := OddAtomicData.radiusWeighted htheta.le a
  let T := OddAtomicData.toTemperedDistribution htheta.le a
  have hdata := physical_eq_ofOdd_of_imaginary_sector htheta.le w hw x
  have heigen : 𝓕 T = w.value • T := by
    simpa only [T, a, OddAtomicData.toTemperedDistribution, LinearMap.coe_comp,
      Function.comp_apply, ← hdata] using meyerSector_fourier_physical htheta.le w x
  have heval := congrArg (fun S : TemperedDistribution ℝ ℂ ↦ S (Gaussian.oddGaussian z)) heigen
  rw [TemperedDistribution.fourier_apply, Gaussian.fourier_oddGaussian,
    map_smul, smul_apply, smul_eq_mul, oddAtomic_oddGaussian_pairing,
    oddAtomic_oddGaussian_pairing] at heval
  change (-Complex.I) * rightHalfPower (upperToRightHalfPlane z) (-(3 / 2 : ℝ)) *
      (2 * ShiftedQSeries.sum b theta (W4 z : ℂ)) =
        w.value * (2 * ShiftedQSeries.sum b theta (z : ℂ)) at heval
  change ShiftedQSeries.sum b theta (W4 z : ℂ) =
    (Complex.I * w.value) * rightHalfPower (upperToRightHalfPlane z) (3 / 2) *
      ShiftedQSeries.sum b theta (z : ℂ)
  apply mul_left_cancel₀
    (mul_ne_zero
      (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
        (rightHalfPower_ne_zero (upperToRightHalfPlane_mem z) (-(3 / 2 : ℝ))))
      (by norm_num : (2 : ℂ) ≠ 0))
  rw [show
      ((-Complex.I) * rightHalfPower (upperToRightHalfPlane z) (-(3 / 2 : ℝ))) * 2 *
          ShiftedQSeries.sum b theta (W4 z : ℂ) =
        ((-Complex.I) * rightHalfPower (upperToRightHalfPlane z) (-(3 / 2 : ℝ))) *
          (2 * ShiftedQSeries.sum b theta (W4 z : ℂ)) by ring_nf,
    heval]
  have hpow :
      rightHalfPower (upperToRightHalfPlane z) (-(3 / 2 : ℝ)) *
        rightHalfPower (upperToRightHalfPlane z) (3 / 2) = 1 := by
    rw [← rightHalfPower_add (upperToRightHalfPlane_mem z),
      show -(3 / 2 : ℝ) + 3 / 2 = 0 by norm_num, rightHalfPower_zero]
  rw [show
      (-Complex.I) * rightHalfPower (upperToRightHalfPlane z) (-(3 / 2 : ℝ)) * 2 *
          (Complex.I * w.value * rightHalfPower (upperToRightHalfPlane z) (3 / 2) *
            ShiftedQSeries.sum b theta (z : ℂ)) =
        ((-Complex.I) * Complex.I) *
          (rightHalfPower (upperToRightHalfPlane z) (-(3 / 2 : ℝ)) *
            rightHalfPower (upperToRightHalfPlane z) (3 / 2)) *
          (w.value * (2 * ShiftedQSeries.sum b theta (z : ℂ))) by ring_nf,
    hpow]
  have hI : (-Complex.I) * Complex.I = 1 := by
    rw [neg_mul, Complex.I_mul_I, neg_neg]
  rw [hI, one_mul]
  simp only [one_mul]

/-- The coefficient map from a real Fourier sector to its automorphic-series space. -/
def realSectorToAutomorphicSeries {theta : ℝ} (htheta : 0 < theta)
    (w : FourierEigenvalue) (hw : w = .one ∨ w = .negOne) :
    MeyerSector htheta.le w →ₗ[ℂ] AutomorphicSeries (1 / 2) theta w.value where
  toFun x := ⟨realSectorCoefficientLM htheta.le w x,
    realSector_frickeCondition htheta w hw x⟩
  map_add' x y := by
    apply Subtype.ext
    exact map_add (realSectorCoefficientLM htheta.le w) x y
  map_smul' c x := by
    apply Subtype.ext
    exact map_smul (realSectorCoefficientLM htheta.le w) c x

theorem realSectorToAutomorphicSeries_injective {theta : ℝ} (htheta : 0 < theta)
    (w : FourierEigenvalue) (hw : w = .one ∨ w = .negOne) :
    Function.Injective (realSectorToAutomorphicSeries htheta w hw) := by
  intro x y hxy
  apply realSectorCoefficientLM_injective htheta w hw
  exact congrArg (fun f : AutomorphicSeries (1 / 2) theta w.value ↦ f.1) hxy

/-- The coefficient map from an imaginary Fourier sector to its automorphic-series space. -/
def imaginarySectorToAutomorphicSeries {theta : ℝ} (htheta : 0 < theta)
    (w : FourierEigenvalue) (hw : w = .I ∨ w = .negI) :
    MeyerSector htheta.le w →ₗ[ℂ]
      AutomorphicSeries (3 / 2) theta (Complex.I * w.value) where
  toFun x :=
    ⟨OddAtomicData.radiusWeighted htheta.le
        (imaginarySectorCoefficientLM htheta.le w x),
      imaginarySector_frickeCondition htheta w hw x⟩
  map_add' x y := by
    apply Subtype.ext
    change OddAtomicData.radiusWeighted htheta.le
        (imaginarySectorCoefficientLM htheta.le w (x + y)) =
      OddAtomicData.radiusWeighted htheta.le
          (imaginarySectorCoefficientLM htheta.le w x) +
        OddAtomicData.radiusWeighted htheta.le
          (imaginarySectorCoefficientLM htheta.le w y)
    rw [map_add, map_add]
  map_smul' c x := by
    apply Subtype.ext
    change OddAtomicData.radiusWeighted htheta.le
        (imaginarySectorCoefficientLM htheta.le w (c • x)) =
      c • OddAtomicData.radiusWeighted htheta.le
        (imaginarySectorCoefficientLM htheta.le w x)
    rw [map_smul, map_smul]

theorem imaginarySectorToAutomorphicSeries_injective {theta : ℝ} (htheta : 0 < theta)
    (w : FourierEigenvalue) (hw : w = .I ∨ w = .negI) :
    Function.Injective (imaginarySectorToAutomorphicSeries htheta w hw) := by
  intro x y hxy
  apply imaginarySectorCoefficientLM_injective htheta w hw
  apply OddAtomicData.radiusWeighted_injective htheta
  exact congrArg
    (fun f : AutomorphicSeries (3 / 2) theta (Complex.I * w.value) ↦ f.1) hxy

end

end MeyerProblem
