import MeyerProblem.Analytic.RightHalfPlanePower
import MeyerProblem.Gaussian.Schwartz

/-!
# Fourier transforms of the paper's Gaussians

For mathlib's convention

`(Fourier f)(xi) = integral x, exp (-2 pi i x xi) f(x)`,

this file proves the exact transforms of the even and odd upper-half-plane Gaussians.  All
fractional powers use `rightHalfPower`, hence the logarithm fixed on the open right half-plane.
-/

namespace MeyerProblem

noncomputable section

open MeasureTheory Set
open scoped FourierTransform RealInnerProductSpace

namespace Gaussian

/-- The upper-half-plane parameter occurring after Fourier transformation:
`z ↦ -1 / (4z)`. -/
def fourierParameter (z : UpperHalfPlane) : UpperHalfPlane :=
  ⟨(-z : ℂ)⁻¹ / 4, by
    simpa [Complex.div_im] using
      div_pos z.im_inv_neg_coe_pos (by norm_num : (0 : ℝ) < 4)⟩

@[simp]
theorem fourierParameter_coe (z : UpperHalfPlane) :
    (fourierParameter z : ℂ) = (-z : ℂ)⁻¹ / 4 :=
  rfl

@[simp]
theorem rightHalfPower_neg_half_eq (z : UpperHalfPlane) :
    rightHalfPower (upperToRightHalfPlane z) (-(1 / 2 : ℝ)) =
      1 / (upperToRightHalfPlane z) ^ (1 / 2 : ℂ) := by
  rw [rightHalfPower_neg (upperToRightHalfPlane_mem z),
    rightHalfPower_eq_cpow (upperToRightHalfPlane_mem z)]
  norm_num [one_div]

private theorem gaussian_eq_mathlib_gaussian (z : UpperHalfPlane) :
    (gaussian z : ℝ → ℂ) =
      fun x : ℝ ↦
        Complex.exp (-(Real.pi : ℂ) * upperToRightHalfPlane z * (x : ℂ) ^ 2) := by
  funext x
  rw [gaussian_apply]
  congr 1
  simp only [upperToRightHalfPlane]
  ring

private theorem fourierParameter_exponent (z : UpperHalfPlane) (x : ℝ) :
    -(Real.pi : ℂ) / upperToRightHalfPlane z * (x : ℂ) ^ 2 =
      2 * (Real.pi : ℂ) * Complex.I * (fourierParameter z : ℂ) * (x : ℂ) ^ 2 := by
  rw [fourierParameter_coe]
  simp only [upperToRightHalfPlane]
  field_simp [z.ne_zero]
  rw [Complex.I_sq]
  ring

/-- Evaluation form of the even Gaussian Fourier formula.  This is the convenient statement for
pairing calculations and pointwise use. -/
@[simp]
theorem fourier_gaussian_apply (z : UpperHalfPlane) (x : ℝ) :
    𝓕 (gaussian z) x =
      rightHalfPower (upperToRightHalfPlane z) (-(1 / 2 : ℝ)) *
        gaussian (fourierParameter z) x := by
  rw [SchwartzMap.fourier_coe, gaussian_eq_mathlib_gaussian,
    congrFun (fourier_gaussian_pi (upperToRightHalfPlane_mem z)) x,
    rightHalfPower_neg_half_eq, gaussian_apply, fourierParameter_exponent]

@[simp]
theorem deriv_gaussian_apply (z : UpperHalfPlane) (x : ℝ) :
    deriv (gaussian z) x =
      4 * (Real.pi : ℂ) * Complex.I * (z : ℂ) * oddGaussian z x := by
  rw [← congrFun iteratedDeriv_one x, iteratedDeriv_gaussian]
  simp [derivativePolynomial, upperHalfPlaneCoefficient, oddGaussian_apply]
  ring

private theorem deriv_gaussian_eq_smul_oddGaussian (z : UpperHalfPlane) :
    deriv (gaussian z : ℝ → ℂ) =
      (4 * (Real.pi : ℂ) * Complex.I * (z : ℂ)) • (oddGaussian z : ℝ → ℂ) := by
  funext x
  simp [deriv_gaussian_apply, smul_eq_mul]

private theorem fourier_const_smul_apply (c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    𝓕 (c • f) x = c * 𝓕 f x := by
  change
    VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) (c • f) x =
      c * VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) f x
  simpa only [Pi.smul_apply, smul_eq_mul] using congrFun
    (VectorFourier.fourierIntegral_const_smul Real.fourierChar volume (innerₗ ℝ) f c) x

/-- The odd Gaussian transform in the quotient form appearing directly in the paper. -/
theorem fourier_oddGaussian_apply_div (z : UpperHalfPlane) (x : ℝ) :
    𝓕 (oddGaussian z) x =
      ((x : ℂ) / (2 * (z : ℂ))) *
        rightHalfPower (upperToRightHalfPlane z) (-(1 / 2 : ℝ)) *
          gaussian (fourierParameter z) x := by
  rw [SchwartzMap.fourier_coe]
  have hDerivIntegrable : Integrable (deriv (gaussian z : ℝ → ℂ)) := by
    rw [deriv_gaussian_eq_smul_oddGaussian]
    exact (oddGaussian z).integrable.smul _
  have hFourier := congrFun
    (Real.fourier_deriv (gaussian z).integrable (gaussian z).differentiable
      hDerivIntegrable) x
  rw [deriv_gaussian_eq_smul_oddGaussian, fourier_const_smul_apply] at hFourier
  simp only [smul_eq_mul] at hFourier
  rw [← SchwartzMap.fourier_coe (gaussian z), fourier_gaussian_apply] at hFourier
  apply mul_left_cancel₀ (a := 4 * (Real.pi : ℂ) * Complex.I * (z : ℂ))
    (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero)
      z.ne_zero)
  rw [hFourier]
  field_simp [z.ne_zero]
  ring

/-- The quotient factor in the odd transform is the selected right-half-plane power of weight
`-3/2`, with the Fourier-convention factor `-i`. -/
theorem oddFourierFactor_eq (z : UpperHalfPlane) :
    -Complex.I * rightHalfPower (upperToRightHalfPlane z) (-(3 / 2 : ℝ)) =
      (1 / (2 * (z : ℂ))) *
        rightHalfPower (upperToRightHalfPlane z) (-(1 / 2 : ℝ)) := by
  rw [show -(3 / 2 : ℝ) = -(1 : ℝ) + -(1 / 2 : ℝ) by norm_num,
    rightHalfPower_add (upperToRightHalfPlane_mem z),
    rightHalfPower_neg (upperToRightHalfPlane_mem z),
    rightHalfPower_one (upperToRightHalfPlane_mem z)]
  suffices -Complex.I * (upperToRightHalfPlane z)⁻¹ = 1 / (2 * (z : ℂ)) by
    calc
      -Complex.I * ((upperToRightHalfPlane z)⁻¹ *
          rightHalfPower (upperToRightHalfPlane z) (-(1 / 2 : ℝ))) =
          (-Complex.I * (upperToRightHalfPlane z)⁻¹) *
            rightHalfPower (upperToRightHalfPlane z) (-(1 / 2 : ℝ)) := by ring
      _ = _ := by rw [this]
  simp only [upperToRightHalfPlane]
  field_simp [z.ne_zero]

/-- Evaluation form of the odd Gaussian Fourier formula, with its selected `-3/2` branch. -/
@[simp]
theorem fourier_oddGaussian_apply (z : UpperHalfPlane) (x : ℝ) :
    𝓕 (oddGaussian z) x =
      (-Complex.I * rightHalfPower (upperToRightHalfPlane z) (-(3 / 2 : ℝ))) *
        oddGaussian (fourierParameter z) x := by
  rw [fourier_oddGaussian_apply_div, oddFourierFactor_eq, oddGaussian_apply, gaussian_apply]
  ring

/-- Bundled even Gaussian Fourier formula. -/
theorem fourier_gaussian (z : UpperHalfPlane) :
    𝓕 (gaussian z) =
      rightHalfPower (upperToRightHalfPlane z) (-(1 / 2 : ℝ)) •
        gaussian (fourierParameter z) := by
  ext x
  simp [smul_eq_mul]

/-- Bundled odd Gaussian Fourier formula. -/
theorem fourier_oddGaussian (z : UpperHalfPlane) :
    𝓕 (oddGaussian z) =
      (-Complex.I * rightHalfPower (upperToRightHalfPlane z) (-(3 / 2 : ℝ))) •
        oddGaussian (fourierParameter z) := by
  ext x
  simp [smul_eq_mul]

/-- The bundled formula evaluated by a tempered distribution. -/
theorem tempered_apply_fourier_gaussian (T : TemperedDistribution ℝ ℂ)
    (z : UpperHalfPlane) :
    T (𝓕 (gaussian z)) =
      rightHalfPower (upperToRightHalfPlane z) (-(1 / 2 : ℝ)) *
        T (gaussian (fourierParameter z)) := by
  rw [fourier_gaussian]
  exact T.map_smul _ _

/-- The bundled odd formula evaluated by a tempered distribution. -/
theorem tempered_apply_fourier_oddGaussian (T : TemperedDistribution ℝ ℂ)
    (z : UpperHalfPlane) :
    T (𝓕 (oddGaussian z)) =
      (-Complex.I * rightHalfPower (upperToRightHalfPlane z) (-(3 / 2 : ℝ))) *
        T (oddGaussian (fourierParameter z)) := by
  rw [fourier_oddGaussian]
  exact T.map_smul _ _

@[simp]
theorem schwartzReflectionCLM_fourier_gaussian (z : UpperHalfPlane) :
    schwartzReflectionCLM (𝓕 (gaussian z)) = 𝓕 (gaussian z) := by
  rw [fourier_gaussian]
  simp

@[simp]
theorem schwartzReflectionCLM_fourier_oddGaussian (z : UpperHalfPlane) :
    schwartzReflectionCLM (𝓕 (oddGaussian z)) = -𝓕 (oddGaussian z) := by
  rw [fourier_oddGaussian]
  simp

@[simp]
theorem fourierParameter_involutive (z : UpperHalfPlane) :
    fourierParameter (fourierParameter z) = z := by
  apply UpperHalfPlane.ext
  simp only [fourierParameter_coe]
  field_simp [z.ne_zero]

/-- The second Fourier transform of an even Gaussian is itself, consistently with reflection. -/
@[simp]
theorem fourier_sq_gaussian (z : UpperHalfPlane) :
    𝓕 (𝓕 (gaussian z)) = gaussian z := by
  rw [schwartz_fourier_sq_eq_reflection, schwartzReflectionCLM_gaussian]

/-- The second Fourier transform of an odd Gaussian is its negative, consistently with
reflection. -/
@[simp]
theorem fourier_sq_oddGaussian (z : UpperHalfPlane) :
    𝓕 (𝓕 (oddGaussian z)) = -oddGaussian z := by
  rw [schwartz_fourier_sq_eq_reflection, schwartzReflectionCLM_oddGaussian]

end Gaussian

end

end MeyerProblem
