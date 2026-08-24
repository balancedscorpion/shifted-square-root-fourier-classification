import MeyerProblem.Modular.CuspHalfExpansion
import MeyerProblem.Modular.WeightZeroCusps
import MeyerProblem.Series.BoundaryGrowth

/-!
# The weight-zero quotient at the cusp `1 / 2`

This file supplies the analytic bridge at the third cusp of `Gamma0(4)`.  Polynomial coefficient
growth only gives a power bound when the numerator is evaluated near the real axis.  After the
exact eta factorization, the half-cusp pullback therefore has power-times-exponential growth with
exponential order `cuspHalfOrder kappa theta`.  If this order is strictly less than one, multiplying
by one ordinary `q`-factor tends to zero.  Periodicity and holomorphy then improve that qualitative
decay to the exact one-`q` exponential rate, which proves that the original pullback is bounded.
-/

namespace MeyerProblem

noncomputable section

open Complex Filter Function Matrix Matrix.SpecialLinearGroup OnePoint Set
open scoped Manifold MatrixGroups Real Topology

namespace Modular

variable {kappa theta : ℝ} {epsilon : ℂ}

/-- Pullback of the weight-zero quotient by the selected scaling matrix at `1 / 2`. -/
def halfCuspQuotientPullback (f : AutomorphicSeries kappa theta epsilon)
    (z : UpperHalfPlane) : ℂ :=
  halfCuspPullback (weightZeroQuotient f) z

@[simp]
theorem halfCuspQuotientPullback_apply
    (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) :
    halfCuspQuotientPullback f z = weightZeroQuotient f (sigma • z) :=
  rfl

/-- The half-cusp pullback is holomorphic on the upper half-plane. -/
theorem mdifferentiable_halfCuspQuotientPullback
    (f : AutomorphicSeries kappa theta epsilon) :
    MDiff (halfCuspQuotientPullback f) := by
  exact (mdifferentiable_weightZeroQuotient f).comp
    (UpperHalfPlane.mdifferentiable_smul (by simp))

/-- Under the sign condition, the half-cusp pullback has period one. -/
theorem halfCuspQuotientPullback_periodic
    (f : AutomorphicSeries kappa theta epsilon) (hepsilon : epsilon ^ 2 = 1) :
    Periodic (halfCuspQuotientPullback f ∘ UpperHalfPlane.ofComplex) 1 :=
  weightZeroQuotient_halfCusp_periodic f hepsilon

/-- The one-`q` twist used to exclude a negative Fourier mode at the half cusp. -/
def halfCuspQuotientTwist (f : AutomorphicSeries kappa theta epsilon)
    (z : UpperHalfPlane) : ℂ :=
  Periodic.qParam 1 (z : ℂ) * halfCuspQuotientPullback f z

@[simp]
theorem halfCuspQuotientTwist_apply
    (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) :
    halfCuspQuotientTwist f z =
      Periodic.qParam 1 (z : ℂ) * halfCuspQuotientPullback f z :=
  rfl

private theorem qParam_one_add_one (z : ℂ) :
    Periodic.qParam 1 (z + 1) = Periodic.qParam 1 z := by
  simp only [Periodic.qParam, ofReal_one, div_one]
  rw [mul_add, Complex.exp_add]
  simp

theorem halfCuspQuotientTwist_periodic
    (f : AutomorphicSeries kappa theta epsilon) (hepsilon : epsilon ^ 2 = 1) :
    Periodic (halfCuspQuotientTwist f ∘ UpperHalfPlane.ofComplex) 1 := by
  intro z
  by_cases hz : 0 < z.im
  · have hz' : 0 < (z + 1).im := by simpa using hz
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz,
      UpperHalfPlane.ofComplex_apply_of_im_pos hz', halfCuspQuotientTwist]
    rw [qParam_one_add_one]
    have harg :
        (⟨z + 1, hz'⟩ : UpperHalfPlane) =
          (1 : ℝ) +ᵥ (⟨z, hz⟩ : UpperHalfPlane) := by
      apply UpperHalfPlane.ext
      simp only [UpperHalfPlane.coe_vadd]
      push_cast
      ring
    rw [harg]
    exact congrArg (Periodic.qParam 1 (z : ℂ) * ·)
      (weightZeroQuotient_halfCusp_vadd_one f hepsilon ⟨z, hz⟩)
  · have hzle : z.im ≤ 0 := le_of_not_gt hz
    have hzle' : (z + 1).im ≤ 0 := by simpa using hzle
    rw [Function.comp_apply, Function.comp_apply,
      UpperHalfPlane.ofComplex_apply_eq_of_im_nonpos hzle' hzle]

/-- The one-`q` twist is holomorphic on the upper half-plane. -/
theorem mdifferentiable_halfCuspQuotientTwist
    (f : AutomorphicSeries kappa theta epsilon) :
    MDiff (halfCuspQuotientTwist f) := by
  have hq : MDiff (fun z : UpperHalfPlane ↦ Periodic.qParam 1 (z : ℂ)) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine (Periodic.differentiable_qParam (h := (1 : ℝ))).differentiableOn.congr ?_
    intro z hz
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  exact hq.mul (mdifferentiable_halfCuspQuotientPullback f)

private theorem sigma_smul_eq_etaSigma (z : UpperHalfPlane) :
    sigma • z = Eta.sigma z := by
  apply UpperHalfPlane.ext
  rw [coe_sigma_smul, Eta.sigma_coe]
  rfl

private theorem norm_exp_real_mul_of_exp_eq
    (k : ℝ) {L w : ℂ} (hw : w ≠ 0) (hL : Complex.exp L = w) :
    ‖Complex.exp ((k : ℂ) * L)‖ = ‖w‖ ^ k := by
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hexp : Real.exp L.re = ‖w‖ := by
    rw [← Complex.norm_exp, hL]
  have hre : L.re = Real.log ‖w‖ := by
    rw [← hexp, Real.log_exp]
  rw [Complex.norm_exp, Real.rpow_def_of_pos hn]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hre]
  congr 1
  ring

/-- Norm form of the exact eta factorization at the half cusp. -/
theorem norm_generalizedEtaProduct_sigma_factorization
    (kappa theta : ℝ) (z : UpperHalfPlane) :
    ‖Eta.generalizedEtaProduct kappa theta (sigma • z)‖ =
      ‖cuspHalfLeadingConstant kappa theta‖ *
        ‖2 * (z : ℂ) + 1‖ ^ kappa *
          Real.exp (-2 * Real.pi * cuspHalfOrder kappa theta * z.im) *
            ‖cuspHalfNormalizedTail kappa theta z‖ := by
  have hdenom : 2 * (z : ℂ) + 1 ≠ 0 := by
    simpa only [Eta.cuspHalfDenominator_coe] using
      (Eta.cuspHalfDenominator z).ne_zero
  have hpower := norm_exp_real_mul_of_exp_eq kappa hdenom (exp_cuspHalfLog z)
  rw [sigma_smul_eq_etaSigma, generalizedEtaProduct_sigma_factorization]
  simp only [norm_mul, hpower, Complex.norm_exp]
  have hre :
      (2 * (Real.pi : ℂ) * Complex.I * (cuspHalfOrder kappa theta : ℂ) *
        (z : ℂ)).re = -2 * Real.pi * cuspHalfOrder kappa theta * z.im := by
    norm_num [Complex.mul_re, Complex.mul_im]
  rw [hre]

/-- The exact power-times-exponential asymptotic at the half cusp from the paper's section *Cusps
and polynomial coefficient growth*, with explicit uniform two-sided constants on the standard
width-one strip.  In particular the normalized order is `cuspHalfOrder kappa theta`; the
polynomial factor comes solely from the weight. -/
theorem phi_cusp_half_asymptotic
    (kappa theta : ℝ) (hkappa : 0 ≤ kappa) :
    ∃ A : ℝ, ∀ z : UpperHalfPlane, A ≤ z.im → 0 ≤ z.re → z.re ≤ 1 →
      ‖cuspHalfLeadingConstant kappa theta‖ * (1 / 2 : ℝ) * (2 * z.im) ^ kappa *
          Real.exp (-2 * Real.pi * cuspHalfOrder kappa theta * z.im) <
        ‖Eta.generalizedEtaProduct kappa theta (sigma • z)‖ ∧
      ‖Eta.generalizedEtaProduct kappa theta (sigma • z)‖ <
        ‖cuspHalfLeadingConstant kappa theta‖ * (3 / 2 : ℝ) * (5 * z.im) ^ kappa *
          Real.exp (-2 * Real.pi * cuspHalfOrder kappa theta * z.im) := by
  obtain ⟨A₀, hA₀⟩ := exists_cuspHalfNormalizedTail_twoSided kappa theta
  refine ⟨max A₀ 1, fun z hz hre0 hre1 ↦ ?_⟩
  have hA : A₀ ≤ z.im := (le_max_left A₀ 1).trans hz
  have him1 : 1 ≤ z.im := (le_max_right A₀ 1).trans hz
  have htail := hA₀ z hA
  have hdenLower : 2 * z.im ≤ ‖2 * (z : ℂ) + 1‖ := by
    have h := Complex.abs_im_le_norm (2 * (z : ℂ) + 1)
    simpa [Complex.mul_im, abs_of_pos z.im_pos] using h
  have hzNorm : ‖(z : ℂ)‖ ≤ z.im + 1 := by
    calc
      ‖(z : ℂ)‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ = z.re + z.im := by rw [abs_of_nonneg hre0, abs_of_pos z.im_pos]
      _ ≤ z.im + 1 := by linarith
  have hdenUpper : ‖2 * (z : ℂ) + 1‖ ≤ 5 * z.im := by
    calc
      ‖2 * (z : ℂ) + 1‖ ≤ ‖2 * (z : ℂ)‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = 2 * ‖(z : ℂ)‖ + 1 := by norm_num
      _ ≤ 2 * (z.im + 1) + 1 := by gcongr
      _ ≤ 5 * z.im := by linarith
  have hdenPos : 0 < ‖2 * (z : ℂ) + 1‖ := by
    exact lt_of_lt_of_le (mul_pos (by norm_num) z.im_pos) hdenLower
  have hrpowLower : (2 * z.im) ^ kappa ≤ ‖2 * (z : ℂ) + 1‖ ^ kappa :=
    Real.rpow_le_rpow (mul_nonneg (by norm_num) z.im_pos.le) hdenLower hkappa
  have hrpowUpper : ‖2 * (z : ℂ) + 1‖ ^ kappa ≤ (5 * z.im) ^ kappa :=
    Real.rpow_le_rpow (norm_nonneg _) hdenUpper hkappa
  have hlead : 0 < ‖cuspHalfLeadingConstant kappa theta‖ :=
    norm_pos_iff.mpr (cuspHalfLeadingConstant_ne_zero kappa theta)
  have hexp : 0 < Real.exp (-2 * Real.pi * cuspHalfOrder kappa theta * z.im) :=
    Real.exp_pos _
  rw [norm_generalizedEtaProduct_sigma_factorization]
  constructor
  · have hrpowPos : 0 < (2 * z.im) ^ kappa :=
      Real.rpow_pos_of_pos (mul_pos (by norm_num) z.im_pos) _
    have hinner :
        (1 / 2 : ℝ) * (2 * z.im) ^ kappa <
          ‖2 * (z : ℂ) + 1‖ ^ kappa * ‖cuspHalfNormalizedTail kappa theta z‖ := by
      calc
        (1 / 2 : ℝ) * (2 * z.im) ^ kappa <
            ‖cuspHalfNormalizedTail kappa theta z‖ * (2 * z.im) ^ kappa :=
          mul_lt_mul_of_pos_right htail.1 hrpowPos
        _ ≤ ‖cuspHalfNormalizedTail kappa theta z‖ *
            ‖2 * (z : ℂ) + 1‖ ^ kappa :=
          mul_le_mul_of_nonneg_left hrpowLower (norm_nonneg _)
        _ = ‖2 * (z : ℂ) + 1‖ ^ kappa *
            ‖cuspHalfNormalizedTail kappa theta z‖ := mul_comm _ _
    calc
      ‖cuspHalfLeadingConstant kappa theta‖ * (1 / 2 : ℝ) * (2 * z.im) ^ kappa *
          Real.exp (-2 * Real.pi * cuspHalfOrder kappa theta * z.im) =
          (‖cuspHalfLeadingConstant kappa theta‖ *
            Real.exp (-2 * Real.pi * cuspHalfOrder kappa theta * z.im)) *
            ((1 / 2 : ℝ) * (2 * z.im) ^ kappa) := by ring
      _ < (‖cuspHalfLeadingConstant kappa theta‖ *
            Real.exp (-2 * Real.pi * cuspHalfOrder kappa theta * z.im)) *
            (‖2 * (z : ℂ) + 1‖ ^ kappa *
              ‖cuspHalfNormalizedTail kappa theta z‖) :=
        mul_lt_mul_of_pos_left hinner (mul_pos hlead hexp)
      _ = ‖cuspHalfLeadingConstant kappa theta‖ *
          ‖2 * (z : ℂ) + 1‖ ^ kappa *
            Real.exp (-2 * Real.pi * cuspHalfOrder kappa theta * z.im) *
              ‖cuspHalfNormalizedTail kappa theta z‖ := by ring
  · have hdenRpowPos : 0 < ‖2 * (z : ℂ) + 1‖ ^ kappa :=
      Real.rpow_pos_of_pos hdenPos _
    have hinner :
        ‖2 * (z : ℂ) + 1‖ ^ kappa * ‖cuspHalfNormalizedTail kappa theta z‖ <
          (5 * z.im) ^ kappa * (3 / 2 : ℝ) := by
      calc
        ‖2 * (z : ℂ) + 1‖ ^ kappa * ‖cuspHalfNormalizedTail kappa theta z‖ <
            ‖2 * (z : ℂ) + 1‖ ^ kappa * (3 / 2 : ℝ) :=
          mul_lt_mul_of_pos_left htail.2 hdenRpowPos
        _ ≤ (5 * z.im) ^ kappa * (3 / 2 : ℝ) := by
          gcongr
    calc
      ‖cuspHalfLeadingConstant kappa theta‖ *
          ‖2 * (z : ℂ) + 1‖ ^ kappa *
            Real.exp (-2 * Real.pi * cuspHalfOrder kappa theta * z.im) *
              ‖cuspHalfNormalizedTail kappa theta z‖ =
          (‖cuspHalfLeadingConstant kappa theta‖ *
            Real.exp (-2 * Real.pi * cuspHalfOrder kappa theta * z.im)) *
            (‖2 * (z : ℂ) + 1‖ ^ kappa *
              ‖cuspHalfNormalizedTail kappa theta z‖) := by ring
      _ < (‖cuspHalfLeadingConstant kappa theta‖ *
            Real.exp (-2 * Real.pi * cuspHalfOrder kappa theta * z.im)) *
            ((5 * z.im) ^ kappa * (3 / 2 : ℝ)) :=
        mul_lt_mul_of_pos_left hinner (mul_pos hlead hexp)
      _ = ‖cuspHalfLeadingConstant kappa theta‖ * (3 / 2 : ℝ) *
          (5 * z.im) ^ kappa *
            Real.exp (-2 * Real.pi * cuspHalfOrder kappa theta * z.im) := by ring

private theorem sigma_smul_im (z : UpperHalfPlane) :
    (sigma • z).im = z.im / Complex.normSq (2 * (z : ℂ) + 1) := by
  rw [← UpperHalfPlane.coe_im, coe_sigma_smul]
  simp only [sigmaComplex, Complex.div_im, Complex.add_re, Complex.mul_re,
    Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  norm_num
  ring

private theorem normSq_two_mul_add_one_pos (z : UpperHalfPlane) :
    0 < Complex.normSq (2 * (z : ℂ) + 1) :=
  Complex.normSq_pos.mpr (by
    intro h
    have hi := congrArg Complex.im h
    simp at hi
    linarith [z.im_pos])

private theorem sigma_smul_im_le_one (z : UpperHalfPlane) (hy : 1 ≤ z.im) :
    (sigma • z).im ≤ 1 := by
  rw [sigma_smul_im]
  apply (div_le_iff₀ (normSq_two_mul_add_one_pos z)).mpr
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  norm_num
  nlinarith [sq_nonneg (2 * z.re + 1), sq_nonneg z.im]

private theorem normSq_two_mul_add_one_le (z : UpperHalfPlane)
    (hy : 1 ≤ z.im) (hre0 : 0 ≤ z.re) (hre1 : z.re ≤ 1) :
    Complex.normSq (2 * (z : ℂ) + 1) ≤ 13 * z.im ^ 2 := by
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  norm_num
  nlinarith [sq_nonneg (2 * z.re + 1), sq_nonneg z.im]

private theorem sigma_smul_im_inv_le (z : UpperHalfPlane)
    (hSq : Complex.normSq (2 * (z : ℂ) + 1) ≤ 13 * z.im ^ 2) :
    ((sigma • z).im)⁻¹ ≤ 13 * z.im := by
  rw [sigma_smul_im, inv_div]
  apply (div_le_iff₀ z.im_pos).mpr
  nlinarith

/-- Quantitative power-times-exponential estimate for the quotient in the standard width-one
strip at the half cusp.  This is the precise estimate used to remove the apparent singularity. -/
theorem exists_halfCuspQuotient_bound_on_strip
    (f : AutomorphicSeries kappa theta epsilon)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N : ℕ, ∃ A : ℝ, ∀ z : UpperHalfPlane,
      A ≤ z.im → 0 ≤ z.re → z.re ≤ 1 →
        ‖halfCuspQuotientPullback f z‖ ≤
          K * z.im ^ N *
            Real.exp (2 * Real.pi * cuspHalfOrder kappa theta * z.im) := by
  rcases ShiftedQSeries.exists_norm_sum_le_inv_im_pow
      (AutomorphicSeries.coeff_polynomialGrowth f) htheta with ⟨C, hC, N, hnum⟩
  rcases exists_cuspHalfNormalizedTail_twoSided kappa theta with ⟨A, htail⟩
  have hconst : 0 < ‖cuspHalfLeadingConstant kappa theta‖ :=
    norm_pos_iff.mpr (cuspHalfLeadingConstant_ne_zero kappa theta)
  let D : ℝ := ‖cuspHalfLeadingConstant kappa theta‖ / 2
  have hD : 0 < D := div_pos hconst (by norm_num)
  let K : ℝ := C * 13 ^ N / D
  have hK : 0 ≤ K := div_nonneg (mul_nonneg hC (by positivity)) hD.le
  refine ⟨K, hK, N, max A 1, ?_⟩
  intro z hz hre0 hre1
  have hy : 1 ≤ z.im := (le_max_right A 1).trans hz
  have hzA : A ≤ z.im := (le_max_left A 1).trans hz
  have hSq := normSq_two_mul_add_one_le z hy hre0 hre1
  have himInv : ((sigma • z).im)⁻¹ ≤ 13 * z.im :=
    sigma_smul_im_inv_le z hSq
  have hnumRaw := hnum ((sigma • z : UpperHalfPlane) : ℂ)
    (by simpa using (sigma • z : UpperHalfPlane).im_pos)
    (by simpa using sigma_smul_im_le_one z hy)
  have hnumFinal : ‖AutomorphicSeries.toFun f (sigma • z)‖ ≤
      C * (13 * z.im) ^ N := by
    rw [AutomorphicSeries.toFun_apply]
    exact hnumRaw.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (inv_nonneg.mpr (sigma • z : UpperHalfPlane).im_pos.le)
        himInv N) hC)
  have hdenomNorm : 1 ≤ ‖2 * (z : ℂ) + 1‖ := by
    calc
      1 ≤ 2 * z.im := by linarith
      _ = |(2 * (z : ℂ) + 1).im| := by
        simp only [Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_im]
        norm_num
        rw [abs_of_pos]
        positivity
      _ ≤ ‖2 * (z : ℂ) + 1‖ := Complex.abs_im_le_norm _
  have hdenomPower : 1 ≤ ‖2 * (z : ℂ) + 1‖ ^ kappa :=
    Real.one_le_rpow hdenomNorm hkappa
  have htailLower : (1 / 2 : ℝ) ≤ ‖cuspHalfNormalizedTail kappa theta z‖ :=
    (htail z hzA).1.le
  have hdenLower :
      D * Real.exp (-2 * Real.pi * cuspHalfOrder kappa theta * z.im) ≤
        ‖Eta.generalizedEtaProduct kappa theta (sigma • z)‖ := by
    rw [norm_generalizedEtaProduct_sigma_factorization]
    dsimp only [D]
    calc
      ‖cuspHalfLeadingConstant kappa theta‖ / 2 *
          Real.exp (-2 * Real.pi * cuspHalfOrder kappa theta * z.im) =
        ‖cuspHalfLeadingConstant kappa theta‖ * 1 *
          Real.exp (-2 * Real.pi * cuspHalfOrder kappa theta * z.im) * (1 / 2) := by
            ring
      _ ≤ ‖cuspHalfLeadingConstant kappa theta‖ *
          ‖2 * (z : ℂ) + 1‖ ^ kappa *
            Real.exp (-2 * Real.pi * cuspHalfOrder kappa theta * z.im) *
              ‖cuspHalfNormalizedTail kappa theta z‖ := by
        gcongr
  have hdenLowerPos :
      0 < D * Real.exp (-2 * Real.pi * cuspHalfOrder kappa theta * z.im) :=
    mul_pos hD (Real.exp_pos _)
  rw [halfCuspQuotientPullback_apply, weightZeroQuotient_apply, norm_div]
  calc
    ‖AutomorphicSeries.toFun f (sigma • z)‖ /
          ‖Eta.generalizedEtaProduct kappa theta (sigma • z)‖ ≤
        (C * (13 * z.im) ^ N) /
          (D * Real.exp (-2 * Real.pi * cuspHalfOrder kappa theta * z.im)) := by
      exact div_le_div₀ (by positivity) hnumFinal hdenLowerPos hdenLower
    _ = K * z.im ^ N *
        Real.exp (2 * Real.pi * cuspHalfOrder kappa theta * z.im) := by
      rw [mul_pow, show
        -2 * Real.pi * cuspHalfOrder kappa theta * z.im =
          -(2 * Real.pi * cuspHalfOrder kappa theta * z.im) by ring,
        Real.exp_neg]
      dsimp only [K]
      field_simp [hD.ne']

private def halfCuspStripRepresentative (z : UpperHalfPlane) : UpperHalfPlane :=
  ((-(⌊z.re⌋ : ℤ) : ℝ) +ᵥ z)

@[simp]
private theorem halfCuspStripRepresentative_im (z : UpperHalfPlane) :
    (halfCuspStripRepresentative z).im = z.im := by
  simp [halfCuspStripRepresentative]

private theorem halfCuspStripRepresentative_re_nonneg (z : UpperHalfPlane) :
    0 ≤ (halfCuspStripRepresentative z).re := by
  change 0 ≤ -((⌊z.re⌋ : ℤ) : ℝ) + z.re
  linarith [Int.floor_le z.re]

private theorem halfCuspStripRepresentative_re_le_one (z : UpperHalfPlane) :
    (halfCuspStripRepresentative z).re ≤ 1 := by
  change -((⌊z.re⌋ : ℤ) : ℝ) + z.re ≤ 1
  linarith [Int.lt_floor_add_one z.re]

private theorem halfCuspStripRepresentative_eq_ofComplex (z : UpperHalfPlane) :
    UpperHalfPlane.ofComplex
      ((z : ℂ) + ((-⌊z.re⌋ : ℤ) : ℂ)) = halfCuspStripRepresentative z := by
  have him : 0 < ((z : ℂ) + ((-⌊z.re⌋ : ℤ) : ℂ)).im := by
    simpa using z.im_pos
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos him]
  apply UpperHalfPlane.ext
  simp only [halfCuspStripRepresentative, UpperHalfPlane.coe_vadd]
  push_cast
  ring

private theorem halfCuspQuotientPullback_stripRepresentative
    (f : AutomorphicSeries kappa theta epsilon) (hepsilon : epsilon ^ 2 = 1)
    (z : UpperHalfPlane) :
    halfCuspQuotientPullback f (halfCuspStripRepresentative z) =
      halfCuspQuotientPullback f z := by
  have hp :=
    (halfCuspQuotientPullback_periodic f hepsilon).int_mul (-⌊z.re⌋) (z : ℂ)
  simp only [Function.comp_apply, mul_one] at hp
  rw [halfCuspStripRepresentative_eq_ofComplex,
    UpperHalfPlane.ofComplex_apply_of_im_pos z.im_pos] at hp
  exact hp

private theorem halfCuspQuotientTwist_stripRepresentative
    (f : AutomorphicSeries kappa theta epsilon) (hepsilon : epsilon ^ 2 = 1)
    (z : UpperHalfPlane) :
    halfCuspQuotientTwist f (halfCuspStripRepresentative z) =
      halfCuspQuotientTwist f z := by
  have hp :=
    (halfCuspQuotientTwist_periodic f hepsilon).int_mul (-⌊z.re⌋) (z : ℂ)
  simp only [Function.comp_apply, mul_one] at hp
  rw [halfCuspStripRepresentative_eq_ofComplex,
    UpperHalfPlane.ofComplex_apply_of_im_pos z.im_pos] at hp
  exact hp

/-- If the normalized half-cusp order is below one, one `q`-factor times the quotient tends to
zero.  This is the quantitative exclusion of all genuinely negative integral Fourier modes. -/
theorem halfCuspQuotientTwist_isZeroAtImInfty
    (f : AutomorphicSeries kappa theta epsilon)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon ^ 2 = 1) (hs : cuspHalfOrder kappa theta < 1) :
    UpperHalfPlane.IsZeroAtImInfty (halfCuspQuotientTwist f) := by
  rcases exists_halfCuspQuotient_bound_on_strip f hkappa htheta with
    ⟨K, hK, N, A, hbound⟩
  let b : ℝ := 2 * Real.pi * (1 - cuspHalfOrder kappa theta)
  have hb : 0 < b := mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr hs)
  have him : Tendsto (fun z : UpperHalfPlane ↦ z.im)
      UpperHalfPlane.atImInfty atTop := by
    rw [UpperHalfPlane.atImInfty]
    exact tendsto_comap
  have hdecayBase :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (N : ℝ) b hb).comp him
  have hdecay := Filter.Tendsto.const_mul K hdecayBase
  simp only [Function.comp_apply, Real.rpow_natCast, mul_zero] at hdecay
  have hdecay' :
      Tendsto (fun z : UpperHalfPlane ↦
        K * z.im ^ N * Real.exp (-b * z.im))
        UpperHalfPlane.atImInfty (nhds 0) := by
    convert hdecay using 1
    funext z
    ring
  have htwistBound : ∀ᶠ z in UpperHalfPlane.atImInfty,
      ‖halfCuspQuotientTwist f z‖ ≤
        K * z.im ^ N * Real.exp (-b * z.im) := by
    change {z : UpperHalfPlane | ‖halfCuspQuotientTwist f z‖ ≤
      K * z.im ^ N * Real.exp (-b * z.im)} ∈ UpperHalfPlane.atImInfty
    rw [UpperHalfPlane.atImInfty_mem]
    refine ⟨max A 1, fun z hz ↦ ?_⟩
    let w := halfCuspStripRepresentative z
    have hwim : w.im = z.im := by
      exact halfCuspStripRepresentative_im z
    have hwA : A ≤ w.im := by
      rw [hwim]
      exact (le_max_left A 1).trans hz
    have hwBound := hbound w hwA
      (halfCuspStripRepresentative_re_nonneg z)
      (halfCuspStripRepresentative_re_le_one z)
    rw [hwim] at hwBound
    calc
      ‖halfCuspQuotientTwist f z‖ = ‖halfCuspQuotientTwist f w‖ := by
        rw [halfCuspQuotientTwist_stripRepresentative f hepsilon z]
      _ = Real.exp (-2 * Real.pi * z.im) * ‖halfCuspQuotientPullback f w‖ := by
        rw [halfCuspQuotientTwist_apply, norm_mul, Periodic.norm_qParam]
        simp only [div_one, UpperHalfPlane.coe_im, hwim]
      _ ≤ Real.exp (-2 * Real.pi * z.im) *
          (K * z.im ^ N *
            Real.exp (2 * Real.pi * cuspHalfOrder kappa theta * z.im)) := by
        exact mul_le_mul_of_nonneg_left hwBound (Real.exp_nonneg _)
      _ = K * z.im ^ N *
          (Real.exp (-2 * Real.pi * z.im) *
            Real.exp (2 * Real.pi * cuspHalfOrder kappa theta * z.im)) := by ring
      _ = K * z.im ^ N * Real.exp (-b * z.im) := by
        rw [← Real.exp_add]
        congr 2
        dsimp only [b]
        ring
  change Tendsto (halfCuspQuotientTwist f)
    UpperHalfPlane.atImInfty (nhds 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (Filter.Eventually.of_forall fun z ↦ norm_nonneg _)
    htwistBound hdecay'

/-- The half-cusp quotient is bounded when its normalized order is strictly below one.  The proof
uses the removable-singularity exponential-decay theorem on the one-`q` twist and then cancels the
exact norm of that `q`-factor. -/
theorem isBoundedAtImInfty_halfCuspQuotientPullback
    (f : AutomorphicSeries kappa theta epsilon)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon ^ 2 = 1) (hs : cuspHalfOrder kappa theta < 1) :
    UpperHalfPlane.IsBoundedAtImInfty (halfCuspQuotientPullback f) := by
  have hzero := halfCuspQuotientTwist_isZeroAtImInfty
    f hkappa htheta hepsilon hs
  have hdecay := hzero.exp_decay_atImInfty one_pos
    (halfCuspQuotientTwist_periodic f hepsilon)
    (mdifferentiable_halfCuspQuotientTwist f)
    hzero.isBoundedAtImInfty
  unfold UpperHalfPlane.IsBoundedAtImInfty Filter.BoundedAtFilter
  rw [Asymptotics.isBigO_iff] at hdecay ⊢
  rcases hdecay with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  filter_upwards [hC] with z hz
  simp only [halfCuspQuotientTwist_apply, norm_mul,
    Periodic.norm_qParam, UpperHalfPlane.coe_im, div_one,
    Real.norm_of_nonneg (Real.exp_pos _).le] at hz
  simp only [Pi.one_apply, norm_one, mul_one]
  have hexp : 0 < Real.exp (-2 * Real.pi * z.im) := Real.exp_pos _
  exact (mul_le_mul_iff_of_pos_left hexp).mp (by simpa [mul_comm] using hz)

/-- The width-one cusp function of the half-cusp pullback has a removable singularity at zero. -/
theorem analyticAt_cuspFunction_halfCuspQuotientPullback
    (f : AutomorphicSeries kappa theta epsilon)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon ^ 2 = 1) (hs : cuspHalfOrder kappa theta < 1) :
    AnalyticAt ℂ
      (UpperHalfPlane.cuspFunction 1 (halfCuspQuotientPullback f)) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
    (halfCuspQuotientPullback_periodic f hepsilon)
    (mdifferentiable_halfCuspQuotientPullback f)
    (isBoundedAtImInfty_halfCuspQuotientPullback f hkappa htheta hepsilon hs)

/-- Intrinsic boundedness of the weight-zero quotient at the cusp `1 / 2`. -/
theorem weightZeroQuotient_isBoundedAt_halfCusp
    (f : AutomorphicSeries kappa theta epsilon)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon ^ 2 = 1) (hs : cuspHalfOrder kappa theta < 1) :
    OnePoint.IsBoundedAt halfCusp (weightZeroQuotient f) 0 := by
  have hc : IsCusp halfCusp
      (MonoidHom.range (mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ)) := by
    rw [isCusp_SL2Z_iff]
    exact ⟨((1 / 2 : ℚ) : OnePoint ℚ), by norm_num [halfCusp]⟩
  rw [OnePoint.isBoundedAt_iff_exists_SL2Z hc]
  refine ⟨sigma, ?_, ?_⟩
  · simpa only [show mapGL ℝ sigma = sigmaGL by rfl, infinityCusp] using
      halfCuspScaling_smul_infinity
  · have h := isBoundedAtImInfty_halfCuspQuotientPullback
      f hkappa htheta hepsilon hs
    convert h using 1
    funext z
    simp only [ModularForm.SL_slash_def, neg_zero, zpow_zero, mul_one,
      halfCuspQuotientPullback_apply]

/-- A negative normalized half-cusp order forces the quotient itself to tend to zero in the
selected cusp chart. -/
theorem halfCuspQuotientPullback_isZeroAtImInfty_of_order_neg
    (f : AutomorphicSeries kappa theta epsilon)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon ^ 2 = 1) (hs : cuspHalfOrder kappa theta < 0) :
    UpperHalfPlane.IsZeroAtImInfty (halfCuspQuotientPullback f) := by
  rcases exists_halfCuspQuotient_bound_on_strip f hkappa htheta with
    ⟨K, hK, N, A, hbound⟩
  let b : ℝ := -2 * Real.pi * cuspHalfOrder kappa theta
  have hb : 0 < b := by
    dsimp only [b]
    calc
      0 < 2 * Real.pi * (-cuspHalfOrder kappa theta) :=
        mul_pos (mul_pos (by norm_num) Real.pi_pos) (neg_pos.mpr hs)
      _ = -2 * Real.pi * cuspHalfOrder kappa theta := by ring
  have him : Tendsto (fun z : UpperHalfPlane ↦ z.im)
      UpperHalfPlane.atImInfty atTop := by
    rw [UpperHalfPlane.atImInfty]
    exact tendsto_comap
  have hdecayBase :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (N : ℝ) b hb).comp him
  have hdecay := Filter.Tendsto.const_mul K hdecayBase
  simp only [Function.comp_apply, Real.rpow_natCast, mul_zero] at hdecay
  have hdecay' :
      Tendsto (fun z : UpperHalfPlane ↦
        K * z.im ^ N * Real.exp (-b * z.im))
        UpperHalfPlane.atImInfty (nhds 0) := by
    convert hdecay using 1
    funext z
    ring
  have hpullbackBound : ∀ᶠ z in UpperHalfPlane.atImInfty,
      ‖halfCuspQuotientPullback f z‖ ≤
        K * z.im ^ N * Real.exp (-b * z.im) := by
    change {z : UpperHalfPlane | ‖halfCuspQuotientPullback f z‖ ≤
      K * z.im ^ N * Real.exp (-b * z.im)} ∈ UpperHalfPlane.atImInfty
    rw [UpperHalfPlane.atImInfty_mem]
    refine ⟨max A 1, fun z hz ↦ ?_⟩
    let w := halfCuspStripRepresentative z
    have hwim : w.im = z.im := halfCuspStripRepresentative_im z
    have hwA : A ≤ w.im := by
      rw [hwim]
      exact (le_max_left A 1).trans hz
    have hwBound := hbound w hwA
      (halfCuspStripRepresentative_re_nonneg z)
      (halfCuspStripRepresentative_re_le_one z)
    rw [hwim] at hwBound
    calc
      ‖halfCuspQuotientPullback f z‖ = ‖halfCuspQuotientPullback f w‖ := by
        rw [halfCuspQuotientPullback_stripRepresentative f hepsilon z]
      _ ≤ K * z.im ^ N *
          Real.exp (2 * Real.pi * cuspHalfOrder kappa theta * z.im) := hwBound
      _ = K * z.im ^ N * Real.exp (-b * z.im) := by
        congr 2
        dsimp only [b]
        ring
  change Tendsto (halfCuspQuotientPullback f)
    UpperHalfPlane.atImInfty (nhds 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (Filter.Eventually.of_forall fun z ↦ norm_nonneg _)
    hpullbackBound hdecay'

/-- For negative half-cusp order, the removable cusp function has value zero. -/
@[simp]
theorem cuspFunction_halfCuspQuotientPullback_zero_of_order_neg
    (f : AutomorphicSeries kappa theta epsilon)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon ^ 2 = 1) (hs : cuspHalfOrder kappa theta < 0) :
    UpperHalfPlane.cuspFunction 1 (halfCuspQuotientPullback f) 0 = 0 :=
  (halfCuspQuotientPullback_isZeroAtImInfty_of_order_neg
    f hkappa htheta hepsilon hs).cuspFunction_apply_zero one_pos

/-- Intrinsic vanishing at the cusp `1 / 2` when the normalized order is negative. -/
theorem weightZeroQuotient_isZeroAt_halfCusp_of_order_neg
    (f : AutomorphicSeries kappa theta epsilon)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon ^ 2 = 1) (hs : cuspHalfOrder kappa theta < 0) :
    OnePoint.IsZeroAt halfCusp (weightZeroQuotient f) 0 := by
  have hc : IsCusp halfCusp
      (MonoidHom.range (mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ)) := by
    rw [isCusp_SL2Z_iff]
    exact ⟨((1 / 2 : ℚ) : OnePoint ℚ), by norm_num [halfCusp]⟩
  rw [OnePoint.isZeroAt_iff_exists_SL2Z hc]
  refine ⟨sigma, ?_, ?_⟩
  · simpa only [show mapGL ℝ sigma = sigmaGL by rfl, infinityCusp] using
      halfCuspScaling_smul_infinity
  · have h := halfCuspQuotientPullback_isZeroAtImInfty_of_order_neg
      f hkappa htheta hepsilon hs
    convert h using 1
    funext z
    simp only [ModularForm.SL_slash_def, neg_zero, zpow_zero, mul_one,
      halfCuspQuotientPullback_apply]

end Modular

end

end MeyerProblem
