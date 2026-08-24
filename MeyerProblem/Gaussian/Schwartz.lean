import MeyerProblem.FourierNormalization
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Gaussian Schwartz functions

This file bundles the even and odd Gaussian test functions used in the paper.  The parameter is in
the upper half-plane and the normalization is

`x ↦ exp (2 * π * I * z * x ^ 2)`.

Only Schwartz membership and elementary reflection properties are established here.  Fourier
identities and regularity in the parameter `z` belong to later modules.
-/

namespace MeyerProblem

noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace Gaussian

/-- The polynomial multiplying the Gaussian after taking `n` real derivatives.

If `g x = exp (-b * x²)`, differentiation sends `P g` to
`(P' - 2 b X P) g`.
-/
def derivativePolynomial (b : ℂ) : ℕ → Polynomial ℂ → Polynomial ℂ
  | 0, P => P
  | n + 1, P =>
      (derivativePolynomial b n P).derivative -
        Polynomial.C (2 * b) * Polynomial.X * derivativePolynomial b n P

private theorem hasDerivAt_polynomial_eval_real (P : Polynomial ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ P.eval (y : ℂ)) (P.derivative.eval (x : ℂ)) x := by
  simpa [Function.comp_def] using
    (P.hasDerivAt (x : ℂ)).comp x Complex.ofRealCLM.hasDerivAt

private theorem hasDerivAt_cexp_neg_mul_sq (b : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (-b * (y : ℂ) ^ 2))
      (Complex.exp (-b * (x : ℂ) ^ 2) * (-b * (2 * (x : ℂ)))) x := by
  have h : HasDerivAt (fun y : ℂ ↦ Complex.exp (-b * y ^ 2))
      (Complex.exp (-b * (x : ℂ) ^ 2) * (-b * (2 * (x : ℂ)))) (x : ℂ) := by
    simpa [Pi.pow_apply] using
      (((hasDerivAt_id (x : ℂ)).pow 2).const_mul (-b)).cexp
  simpa [Function.comp_def] using h.comp x Complex.ofRealCLM.hasDerivAt

/-- Exact formula for every real derivative of a polynomial times a complex Gaussian. -/
theorem iteratedDeriv_polynomial_mul_cexp_neg_quadratic
    (P : Polynomial ℂ) (b : ℂ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ ↦ P.eval (y : ℂ) * Complex.exp (-b * (y : ℂ) ^ 2)) x =
      (derivativePolynomial b n P).eval (x : ℂ) * Complex.exp (-b * (x : ℂ) ^ 2) := by
  induction n generalizing x with
  | zero => simp [derivativePolynomial]
  | succ n ih =>
      rw [iteratedDeriv_succ]
      have hfun : iteratedDeriv n
          (fun y : ℝ ↦ P.eval (y : ℂ) * Complex.exp (-b * (y : ℂ) ^ 2)) =
          fun y : ℝ ↦
            (derivativePolynomial b n P).eval (y : ℂ) *
              Complex.exp (-b * (y : ℂ) ^ 2) := by
        funext y
        exact ih y
      rw [hfun]
      change deriv
          ((fun y : ℝ ↦ (derivativePolynomial b n P).eval (y : ℂ)) *
            fun y : ℝ ↦ Complex.exp (-b * (y : ℂ) ^ 2)) x = _
      convert
        ((hasDerivAt_polynomial_eval_real (derivativePolynomial b n P) x).mul
          (hasDerivAt_cexp_neg_mul_sq b x)).deriv using 1
      all_goals
        simp [derivativePolynomial, Polynomial.eval_sub, Polynomial.eval_mul]
        ring

/-- A complex polynomial restricted to the real line has temperate growth. -/
theorem polynomial_eval_real_hasTemperateGrowth (P : Polynomial ℂ) :
    Function.HasTemperateGrowth (fun x : ℝ ↦ P.eval (x : ℂ)) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
      convert hP.add hQ using 1
      ext x
      simp
  | monomial n a =>
      have hpow : Function.HasTemperateGrowth (fun x : ℝ ↦ (x : ℂ) ^ n) := by
        fun_prop
      have h := (Function.HasTemperateGrowth.const a).smul hpow
      have hfun : ((fun _ : ℝ ↦ a) • fun x : ℝ ↦ (x : ℂ) ^ n) =
          fun x : ℝ ↦ a * (x : ℂ) ^ n := by
        funext x
        simp [smul_eq_mul]
      rw [hfun] at h
      simpa only [Polynomial.eval_monomial] using h

/-- Polynomially weighted complex Gaussians, together with any additional power of `|x|`, are
uniformly bounded when the quadratic coefficient has positive real part. -/
theorem exists_polynomial_mul_cexp_neg_quadratic_bound
    (P : Polynomial ℂ) {b : ℂ} (hb : 0 < b.re) (k : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ,
      |x| ^ k * ‖P.eval (x : ℂ) * Complex.exp (-b * (x : ℂ) ^ 2)‖ ≤ C := by
  obtain ⟨d, C, hC, hP⟩ :=
    (polynomial_eval_real_hasTemperateGrowth P).norm_iteratedFDeriv_le_uniform 0
  have hP0 (x : ℝ) : ‖P.eval (x : ℂ)‖ ≤ C * (1 + |x|) ^ d := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hP 0 le_rfl x
  let H : ℝ → ℝ := fun x ↦
    |x| ^ k * ‖P.eval (x : ℂ) * Complex.exp (-b * (x : ℂ) ^ 2)‖
  let B : ℝ → ℝ := fun x ↦ |x| ^ (k + d) * Real.exp (-b.re * x ^ 2)
  have hB : Tendsto B (cocompact ℝ) (𝓝 0) := by
    simpa only [B, ← Real.rpow_natCast, Nat.cast_add] using
      tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact hb (k + d : ℝ)
  have hO : H =O[cocompact ℝ] B := by
    apply Asymptotics.IsBigO.of_bound (C * 2 ^ d)
    filter_upwards
      [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hx
    have hx' : 1 + |x| ≤ 2 * |x| := by
      rw [Real.norm_eq_abs] at hx
      linarith
    have hraw : H x ≤ (C * 2 ^ d) * B x := by
      calc
        H x = |x| ^ k * ‖P.eval (x : ℂ)‖ * Real.exp (-b.re * x ^ 2) := by
          simp only [H, norm_mul, norm_cexp_neg_mul_sq]
          ring
        _ ≤ |x| ^ k * (C * (1 + |x|) ^ d) * Real.exp (-b.re * x ^ 2) := by
          gcongr
          exact hP0 x
        _ ≤ |x| ^ k * (C * (2 * |x|) ^ d) * Real.exp (-b.re * x ^ 2) := by
          gcongr
        _ = (C * 2 ^ d) * B x := by
          simp only [B, mul_pow, pow_add]
          ring
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ H x),
      abs_of_nonneg (by positivity : 0 ≤ B x)] using hraw
  have hH : Tendsto H (cocompact ℝ) (𝓝 0) := hO.trans_tendsto hB
  have hHcont : Continuous H := by
    fun_prop
  have hHbounded : Bornology.IsBounded (Set.range H) :=
    hHcont.isBounded_range_iff_isBigO.mpr (hH.isBigO_one ℝ)
  obtain ⟨M, hM⟩ := hHbounded.exists_norm_le
  refine ⟨M, fun x ↦ ?_⟩
  have hxM := hM (H x) ⟨x, rfl⟩
  simpa only [H, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ H x)] using hxM

/-- A polynomial times `exp (-b x²)`, for `re b > 0`, as a bundled Schwartz function.

This is the current-mathlib replacement for the roadmap's proposed `IsSchwartzMap` helper:
`SchwartzMap` is itself the structure containing smoothness and all rapid-decay estimates.
-/
def polynomialGaussian (P : Polynomial ℂ) (b : ℂ) (hb : 0 < b.re) : SchwartzMap ℝ ℂ where
  toFun x := P.eval (x : ℂ) * Complex.exp (-b * (x : ℂ) ^ 2)
  smooth' := by
    have hG : ContDiff ℝ ∞ (fun x : ℝ ↦ Complex.exp (-b * (x : ℂ) ^ 2)) := by
      have hOfReal : ContDiff ℝ ∞ (fun x : ℝ ↦ (x : ℂ)) := Complex.ofRealCLM.contDiff
      fun_prop
    exact (polynomial_eval_real_hasTemperateGrowth P).1.mul hG
  decay' k n := by
    obtain ⟨C, hC⟩ :=
      exists_polynomial_mul_cexp_neg_quadratic_bound (derivativePolynomial b n P) hb k
    refine ⟨C, fun x ↦ ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_polynomial_mul_cexp_neg_quadratic]
    simpa only [Real.norm_eq_abs] using hC x

@[simp]
theorem polynomialGaussian_apply (P : Polynomial ℂ) (b : ℂ) (hb : 0 < b.re) (x : ℝ) :
    polynomialGaussian P b hb x =
      P.eval (x : ℂ) * Complex.exp (-b * (x : ℂ) ^ 2) :=
  rfl

/-- Exact derivative formula for the bundled polynomial Gaussian. -/
theorem iteratedDeriv_polynomialGaussian (P : Polynomial ℂ) (b : ℂ) (hb : 0 < b.re)
    (n : ℕ) (x : ℝ) :
    iteratedDeriv n (polynomialGaussian P b hb) x =
      (derivativePolynomial b n P).eval (x : ℂ) * Complex.exp (-b * (x : ℂ) ^ 2) :=
  iteratedDeriv_polynomial_mul_cexp_neg_quadratic P b n x

/-- The positive real Gaussian `exp (-a x²)`, useful in Gaussian totality arguments. -/
def realGaussian (a : ℝ) (ha : 0 < a) : SchwartzMap ℝ ℂ :=
  polynomialGaussian 1 (a : ℂ) (by simpa using ha)

@[simp]
theorem realGaussian_apply (a : ℝ) (ha : 0 < a) (x : ℝ) :
    realGaussian a ha x = Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2) := by
  simp [realGaussian]

@[simp]
theorem norm_realGaussian_apply (a : ℝ) (ha : 0 < a) (x : ℝ) :
    ‖realGaussian a ha x‖ = Real.exp (-a * x ^ 2) := by
  rw [realGaussian_apply, norm_cexp_neg_mul_sq]
  simp

@[simp]
theorem realGaussian_neg_apply (a : ℝ) (ha : 0 < a) (x : ℝ) :
    realGaussian a ha (-x) = realGaussian a ha x := by
  simp [realGaussian_apply]

theorem realGaussian_even (a : ℝ) (ha : 0 < a) : Function.Even (realGaussian a ha) :=
  realGaussian_neg_apply a ha

/-- The coefficient `b` for which the paper's Gaussian is `exp (-b x²)`. -/
def upperHalfPlaneCoefficient (z : UpperHalfPlane) : ℂ :=
  -(2 * (Real.pi : ℂ) * Complex.I * (z : ℂ))

@[simp]
theorem upperHalfPlaneCoefficient_re (z : UpperHalfPlane) :
    (upperHalfPlaneCoefficient z).re = 2 * Real.pi * z.im := by
  simp [upperHalfPlaneCoefficient, Complex.mul_re, UpperHalfPlane.coe_im]

theorem upperHalfPlaneCoefficient_re_pos (z : UpperHalfPlane) :
    0 < (upperHalfPlaneCoefficient z).re := by
  rw [upperHalfPlaneCoefficient_re]
  positivity

/-- The paper's even Gaussian `x ↦ exp (2π i z x²)`. -/
def gaussian (z : UpperHalfPlane) : SchwartzMap ℝ ℂ :=
  polynomialGaussian 1 (upperHalfPlaneCoefficient z) (upperHalfPlaneCoefficient_re_pos z)

@[simp]
theorem gaussian_apply (z : UpperHalfPlane) (x : ℝ) :
    gaussian z x =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) * (x : ℂ) ^ 2) := by
  simp [gaussian, upperHalfPlaneCoefficient]

@[simp]
theorem norm_gaussian_apply (z : UpperHalfPlane) (x : ℝ) :
    ‖gaussian z x‖ = Real.exp (-(2 * Real.pi * z.im) * x ^ 2) := by
  simp only [gaussian, polynomialGaussian_apply, Polynomial.eval_one, one_mul]
  rw [norm_cexp_neg_mul_sq, upperHalfPlaneCoefficient_re]

@[simp]
theorem gaussian_neg_apply (z : UpperHalfPlane) (x : ℝ) :
    gaussian z (-x) = gaussian z x := by
  simp [gaussian_apply]

theorem gaussian_even (z : UpperHalfPlane) : Function.Even (gaussian z) :=
  gaussian_neg_apply z

/-- Every derivative of the paper's even Gaussian is an explicit polynomial times that
Gaussian. -/
theorem iteratedDeriv_gaussian (z : UpperHalfPlane) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (gaussian z) x =
      (derivativePolynomial (upperHalfPlaneCoefficient z) n 1).eval (x : ℂ) *
        Complex.exp (-(upperHalfPlaneCoefficient z) * (x : ℂ) ^ 2) :=
  iteratedDeriv_polynomialGaussian 1 (upperHalfPlaneCoefficient z)
    (upperHalfPlaneCoefficient_re_pos z) n x

/-- The paper's odd Gaussian `x ↦ x exp (2π i z x²)`. -/
def oddGaussian (z : UpperHalfPlane) : SchwartzMap ℝ ℂ :=
  polynomialGaussian Polynomial.X (upperHalfPlaneCoefficient z)
    (upperHalfPlaneCoefficient_re_pos z)

@[simp]
theorem oddGaussian_apply (z : UpperHalfPlane) (x : ℝ) :
    oddGaussian z x =
      (x : ℂ) * Complex.exp
        (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) * (x : ℂ) ^ 2) := by
  simp [oddGaussian, upperHalfPlaneCoefficient]

@[simp]
theorem oddGaussian_neg_apply (z : UpperHalfPlane) (x : ℝ) :
    oddGaussian z (-x) = -oddGaussian z x := by
  simp [oddGaussian_apply]

theorem oddGaussian_odd (z : UpperHalfPlane) : Function.Odd (oddGaussian z) :=
  oddGaussian_neg_apply z

/-- Every derivative of the paper's odd Gaussian is an explicit polynomial times the same
Gaussian. -/
theorem iteratedDeriv_oddGaussian (z : UpperHalfPlane) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (oddGaussian z) x =
      (derivativePolynomial (upperHalfPlaneCoefficient z) n Polynomial.X).eval (x : ℂ) *
        Complex.exp (-(upperHalfPlaneCoefficient z) * (x : ℂ) ^ 2) :=
  iteratedDeriv_polynomialGaussian Polynomial.X (upperHalfPlaneCoefficient z)
    (upperHalfPlaneCoefficient_re_pos z) n x

@[simp]
theorem schwartzReflectionCLM_gaussian (z : UpperHalfPlane) :
    schwartzReflectionCLM (gaussian z) = gaussian z := by
  ext x
  simp

@[simp]
theorem schwartzReflectionCLM_oddGaussian (z : UpperHalfPlane) :
    schwartzReflectionCLM (oddGaussian z) = -oddGaussian z := by
  ext x
  simp

end Gaussian

end

end MeyerProblem
