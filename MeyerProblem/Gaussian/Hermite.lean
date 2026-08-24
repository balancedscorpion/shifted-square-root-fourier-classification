import MeyerProblem.Gaussian.ParameterHolomorphy
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian

/-!
# Polynomial and Hermite Gaussians

This file supplies the algebraic part of Gaussian totality.  Differentiating a positive-scale
Gaussian with respect to its scale inserts `-x²`; consequently an annihilating tempered
distribution annihilates every monomial Gaussian of the matching parity.  The differentiation is
performed through `Gaussian.ParameterHolomorphy`, so the limit is taken in the Schwartz topology,
not merely pointwise or in `L²`.
-/

namespace MeyerProblem

noncomputable section

open Complex Filter Function Set
open scoped Real Topology

namespace Gaussian

/-- The monomial Gaussian `x^n exp (-a x²)` at positive real scale. -/
def monomialGaussian (n : ℕ) (a : ℝ) (ha : 0 < a) : SchwartzMap ℝ ℂ :=
  polynomialGaussian (Polynomial.X ^ n) (a : ℂ) (by simpa using ha)

@[simp]
theorem monomialGaussian_apply (n : ℕ) (a : ℝ) (ha : 0 < a) (x : ℝ) :
    monomialGaussian n a ha x =
      (x : ℂ) ^ n * Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2) := by
  simp [monomialGaussian, polynomialGaussian_apply, Polynomial.eval_pow]

@[simp]
theorem monomialGaussian_zero (a : ℝ) (ha : 0 < a) :
    monomialGaussian 0 a ha = realGaussian a ha := by
  ext x
  simp

@[simp]
theorem monomialGaussian_one (a : ℝ) (ha : 0 < a) :
    monomialGaussian 1 a ha =
      polynomialGaussian Polynomial.X (a : ℂ) (by simpa using ha) := by
  simp [monomialGaussian]

/-- Reflection acts diagonally on monomial Gaussians. -/
theorem schwartzReflectionCLM_monomialGaussian (n : ℕ) (a : ℝ) (ha : 0 < a) :
    schwartzReflectionCLM (monomialGaussian n a ha) =
      ((-1 : ℂ) ^ n) • monomialGaussian n a ha := by
  ext x
  rw [schwartzReflectionCLM_apply, monomialGaussian_apply,
    show (((-1 : ℂ) ^ n) • monomialGaussian n a ha) x =
        (-1 : ℂ) ^ n * monomialGaussian n a ha x by rfl,
    monomialGaussian_apply]
  rw [Complex.ofReal_neg, neg_pow, neg_sq]
  ring

/-- The upper-half-plane point corresponding to the positive-scale kernel `exp (-a x²)`. -/
def positiveScaleParameter (a : ℝ) (ha : 0 < a) : UpperHalfPlane where
  coe := Complex.I * (a : ℂ) / (2 * (Real.pi : ℂ))
  coe_im_pos := by
    simp [Complex.div_im]
    positivity

@[simp]
theorem positiveScaleParameter_coe (a : ℝ) (ha : 0 < a) :
    (positiveScaleParameter a ha : ℂ) =
      Complex.I * (a : ℂ) / (2 * (Real.pi : ℂ)) :=
  rfl

@[simp]
theorem upperHalfPlaneCoefficient_positiveScaleParameter (a : ℝ) (ha : 0 < a) :
    upperHalfPlaneCoefficient (positiveScaleParameter a ha) = (a : ℂ) := by
  simp only [upperHalfPlaneCoefficient, positiveScaleParameter_coe]
  field_simp [Real.pi_ne_zero]
  rw [Complex.I_sq]
  ring

/-- The everywhere-defined scalar pairing used to differentiate in the positive scale. -/
def scalePairingExtension (T : TemperedDistribution ℝ ℂ) (P : Polynomial ℂ) (a : ℝ) : ℂ :=
  T (polynomialGaussianExtension P
    (Complex.I * (a : ℂ) / (2 * (Real.pi : ℂ))))

theorem scalePairingExtension_of_pos (T : TemperedDistribution ℝ ℂ) (P : Polynomial ℂ)
    (a : ℝ) (ha : 0 < a) :
    scalePairingExtension T P a =
      T (polynomialGaussian P (a : ℂ) (by simpa using ha)) := by
  rw [scalePairingExtension]
  let z := positiveScaleParameter a ha
  have hz : Complex.I * (a : ℂ) / (2 * (Real.pi : ℂ)) = (z : ℂ) := rfl
  rw [hz, polynomialGaussianExtension_coe]
  apply congrArg T
  ext x
  simp [polynomialGaussian_apply,
    show upperHalfPlaneCoefficient z = (a : ℂ) from
      upperHalfPlaneCoefficient_positiveScaleParameter a ha]

/-- Differentiating the scale pairing inserts `-x²`.  This is the topology-correct bridge from
the one-parameter Gaussian family to polynomial Gaussians. -/
theorem hasDerivAt_scalePairingExtension (T : TemperedDistribution ℝ ℂ)
    (P : Polynomial ℂ) (a : ℝ) (ha : 0 < a) :
    HasDerivAt (scalePairingExtension T P)
      (-T (polynomialGaussian (Polynomial.X ^ 2 * P) (a : ℂ) (by simpa using ha))) a := by
  change HasDerivAt
    ((fun w : ℂ ↦ T (polynomialGaussianExtension P w)) ∘
      fun s : ℝ ↦ Complex.I * (s : ℂ) / (2 * (Real.pi : ℂ)))
    (-T (polynomialGaussian (Polynomial.X ^ 2 * P) (a : ℂ) (by simpa using ha))) a
  let z := positiveScaleParameter a ha
  have houter := hasDerivAt_temperedDistribution_polynomialGaussian T P z
  have hpath : HasDerivAt
      (fun s : ℝ ↦ Complex.I * (s : ℂ) / (2 * (Real.pi : ℂ)))
      (Complex.I / (2 * (Real.pi : ℂ))) a := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
      ((Complex.ofRealCLM.hasDerivAt.const_mul Complex.I).div_const
        (2 * (Real.pi : ℂ)))
  have hz : (z : ℂ) = Complex.I * (a : ℂ) / (2 * (Real.pi : ℂ)) := rfl
  rw [hz] at houter
  have hcomp := houter.comp a hpath
  rw [polynomialGaussianParameterDerivative_eq] at hcomp
  have hvalue :
      T (polynomialGaussian
          (Polynomial.C (2 * (Real.pi : ℂ) * Complex.I) * Polynomial.X ^ 2 * P)
          (upperHalfPlaneCoefficient z) (upperHalfPlaneCoefficient_re_pos z)) =
        (2 * (Real.pi : ℂ) * Complex.I) *
          T (polynomialGaussian (Polynomial.X ^ 2 * P) (a : ℂ) (by simpa using ha)) := by
    have heq :
        polynomialGaussian
            (Polynomial.C (2 * (Real.pi : ℂ) * Complex.I) * Polynomial.X ^ 2 * P)
            (upperHalfPlaneCoefficient z) (upperHalfPlaneCoefficient_re_pos z) =
          (2 * (Real.pi : ℂ) * Complex.I) •
            polynomialGaussian (Polynomial.X ^ 2 * P) (a : ℂ) (by simpa using ha) := by
      ext x
      simp [polynomialGaussian_apply, Polynomial.eval_mul,
        show upperHalfPlaneCoefficient z = (a : ℂ) from
          upperHalfPlaneCoefficient_positiveScaleParameter a ha]
      ring
    rw [heq, map_smul]
    rfl
  rw [hvalue] at hcomp
  have hscalar :
      (2 * (Real.pi : ℂ) * Complex.I) *
          (Complex.I / (2 * (Real.pi : ℂ))) = -1 := by
    field_simp [Real.pi_ne_zero]
    rw [Complex.I_sq]
  apply hcomp.congr_deriv
  calc
      (2 * (Real.pi : ℂ) * Complex.I) *
            T (polynomialGaussian (Polynomial.X ^ 2 * P) (a : ℂ) (by simpa using ha)) *
          (Complex.I / (2 * (Real.pi : ℂ))) =
        ((2 * (Real.pi : ℂ) * Complex.I) *
          (Complex.I / (2 * (Real.pi : ℂ)))) *
            T (polynomialGaussian (Polynomial.X ^ 2 * P) (a : ℂ) (by simpa using ha)) := by ring
      _ = -1 * T (polynomialGaussian (Polynomial.X ^ 2 * P) (a : ℂ)
          (by simpa using ha)) := by rw [hscalar]
      _ = -T (polynomialGaussian (Polynomial.X ^ 2 * P) (a : ℂ)
          (by simpa using ha)) := neg_one_mul _

/-- If a polynomial Gaussian pairing vanishes at every positive scale, the same is true after
multiplication by `x²`. -/
theorem annihilates_mul_X_sq_of_annihilates
    (T : TemperedDistribution ℝ ℂ) (P : Polynomial ℂ)
    (hP : ∀ a : ℝ, ∀ ha : 0 < a,
      T (polynomialGaussian P (a : ℂ) (by simpa using ha)) = 0) :
    ∀ a : ℝ, ∀ ha : 0 < a,
      T (polynomialGaussian (Polynomial.X ^ 2 * P) (a : ℂ) (by simpa using ha)) = 0 := by
  intro a ha
  have hzero : HasDerivAt (scalePairingExtension T P) 0 a := by
    have hevent : scalePairingExtension T P =ᶠ[nhds a] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds ha] with b hb
      rw [scalePairingExtension_of_pos T P b hb, hP b hb]
    exact (hasDerivAt_const (x := a) (c := (0 : ℂ))).congr_of_eventuallyEq hevent
  have hscale := hasDerivAt_scalePairingExtension T P a ha
  have := hscale.unique hzero
  simpa only [neg_eq_zero] using this

/-- An annihilator of positive-scale even Gaussians annihilates every even monomial Gaussian. -/
theorem annihilates_even_monomialGaussians
    (T : TemperedDistribution ℝ ℂ)
    (hT : ∀ a : ℝ, ∀ ha : 0 < a, T (realGaussian a ha) = 0) :
    ∀ n : ℕ, ∀ a : ℝ, ∀ ha : 0 < a,
      T (monomialGaussian (2 * n) a ha) = 0 := by
  intro n
  induction n with
  | zero =>
      intro a ha
      simpa using hT a ha
  | succ n ih =>
      have hstep := annihilates_mul_X_sq_of_annihilates T (Polynomial.X ^ (2 * n))
        (fun a ha ↦ by simpa [monomialGaussian] using ih a ha)
      intro a ha
      have hpoly : (Polynomial.X : Polynomial ℂ) ^ (2 * (n + 1)) =
          Polynomial.X ^ 2 * Polynomial.X ^ (2 * n) := by
        rw [show 2 * (n + 1) = 2 + 2 * n by omega, pow_add]
      simpa only [monomialGaussian, hpoly] using hstep a ha

/-- An annihilator of positive-scale odd Gaussians annihilates every odd monomial Gaussian. -/
theorem annihilates_odd_monomialGaussians
    (T : TemperedDistribution ℝ ℂ)
    (hT : ∀ a : ℝ, ∀ ha : 0 < a,
      T (monomialGaussian 1 a ha) = 0) :
    ∀ n : ℕ, ∀ a : ℝ, ∀ ha : 0 < a,
      T (monomialGaussian (2 * n + 1) a ha) = 0 := by
  intro n
  induction n with
  | zero =>
      intro a ha
      simpa using hT a ha
  | succ n ih =>
      have hstep := annihilates_mul_X_sq_of_annihilates T
        (Polynomial.X ^ (2 * n + 1))
        (fun a ha ↦ by simpa [monomialGaussian] using ih a ha)
      intro a ha
      have hpoly : (Polynomial.X : Polynomial ℂ) ^ (2 * (n + 1) + 1) =
          Polynomial.X ^ 2 * Polynomial.X ^ (2 * n + 1) := by
        rw [show 2 * (n + 1) + 1 = 2 + (2 * n + 1) by omega, pow_add]
      simpa only [monomialGaussian, hpoly] using hstep a ha

/-- The probabilists' Hermite polynomial with coefficients promoted to `ℂ`. -/
def complexHermitePolynomial (n : ℕ) : Polynomial ℂ :=
  (Polynomial.hermite n).map (Int.castRingHom ℂ)

/-- The standard Hermite function, without an inessential `L²` normalization constant. -/
def hermiteFunction (n : ℕ) : SchwartzMap ℝ ℂ :=
  polynomialGaussian (complexHermitePolynomial n) (1 / 2 : ℂ) (by norm_num)

@[simp]
theorem hermiteFunction_apply (n : ℕ) (x : ℝ) :
    hermiteFunction n x =
      (complexHermitePolynomial n).eval (x : ℂ) *
        Complex.exp (-(1 / 2 : ℂ) * (x : ℂ) ^ 2) :=
  rfl

end Gaussian

end

end MeyerProblem
