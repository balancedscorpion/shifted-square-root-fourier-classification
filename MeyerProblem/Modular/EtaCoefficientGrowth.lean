import Mathlib.NumberTheory.ModularForms.Bounds
import MeyerProblem.Eta.QExpansion
import MeyerProblem.Modular.CuspHalfExpansion
import MeyerProblem.Modular.CuspClassification
import MeyerProblem.Modular.RealWeightAutomorphy
import MeyerProblem.PolynomialGrowth

/-!
# Polynomial growth of the generalized eta-product coefficients

This file proves the real-weight fundamental-domain estimate needed to package the generalized
eta product as an automorphic series.  Polynomial growth is a conclusion: no coefficient-growth
hypothesis is included in any definition below.
-/

namespace MeyerProblem

noncomputable section

open Complex Filter Function Matrix Matrix.SpecialLinearGroup Set
open scoped Manifold MatrixGroups Real Topology

namespace Modular

/-- The real-weight Petersson norm of the generalized eta product. -/
def etaPeterssonNorm (kappa theta : ℝ) (z : UpperHalfPlane) : ℝ :=
  ‖Eta.generalizedEtaProduct kappa theta z‖ * z.im ^ (kappa / 2)

theorem continuous_etaPeterssonNorm (kappa theta : ℝ) :
    Continuous (etaPeterssonNorm kappa theta) := by
  unfold etaPeterssonNorm
  exact (Eta.mdifferentiable_generalizedEtaProduct kappa theta).continuous.norm.mul
    (UpperHalfPlane.continuous_im.rpow_const fun z ↦ .inl z.im_ne_zero)

private theorem norm_rpow_mul_im_div_normSq_rpow
    (kappa y : ℝ) (hy : 0 < y) (w : ℂ) (hw : w ≠ 0) :
    ‖w‖ ^ kappa * (y / Complex.normSq w) ^ (kappa / 2) = y ^ (kappa / 2) := by
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [Complex.normSq_eq_norm_sq, Real.div_rpow hy.le (sq_nonneg ‖w‖),
    ← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul hn.le]
  field_simp [Real.rpow_pos_of_pos hn]
  congr 1
  ring

/-- The Petersson norm is genuinely invariant under `Γ₀(4)`. -/
theorem etaPeterssonNorm_Gamma0Four (kappa theta : ℝ) (gamma : Gamma0Four)
    (z : UpperHalfPlane) :
    etaPeterssonNorm kappa theta ((gamma : SL(2, ℤ)) • z) =
      etaPeterssonNorm kappa theta z := by
  rw [etaPeterssonNorm, etaPeterssonNorm,
    norm_generalizedEtaProduct_Gamma0Four kappa theta gamma z,
    ModularGroup.im_smul_eq_div_normSq]
  change
    ‖slDenom (gamma : SL(2, ℤ)) z‖ ^ kappa *
          ‖Eta.generalizedEtaProduct kappa theta z‖ *
        (z.im / Complex.normSq (slDenom (gamma : SL(2, ℤ)) z)) ^ (kappa / 2) = _
  have hcancel := norm_rpow_mul_im_div_normSq_rpow kappa z.im z.im_pos
    (slDenom (gamma : SL(2, ℤ)) z) (slDenom_ne_zero _ _)
  calc
    _ = ‖Eta.generalizedEtaProduct kappa theta z‖ *
        (‖slDenom (gamma : SL(2, ℤ)) z‖ ^ kappa *
          (z.im / Complex.normSq (slDenom (gamma : SL(2, ℤ)) z)) ^ (kappa / 2)) := by
      ring
    _ = _ := by rw [hcancel]

/-- At the cusp at infinity, the Petersson norm grows by at most the natural real-weight
power.  The positive shifted order supplies the required bounded exponential. -/
theorem etaPeterssonNorm_isBigO_atImInfty (kappa theta : ℝ) (htheta : 0 < theta) :
    etaPeterssonNorm kappa theta =O[UpperHalfPlane.atImInfty]
      fun z : UpperHalfPlane ↦ z.im ^ (kappa / 2) := by
  rcases UpperHalfPlane.isBoundedAtImInfty_iff.mp
      (Eta.isBoundedAtImInfty_generalizedEtaTail kappa theta) with ⟨M, A, htail⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨max M 0, ?_⟩
  change {z : UpperHalfPlane |
    ‖etaPeterssonNorm kappa theta z‖ ≤
      max M 0 * ‖z.im ^ (kappa / 2)‖} ∈ UpperHalfPlane.atImInfty
  rw [UpperHalfPlane.atImInfty_mem]
  refine ⟨max A 0, fun z hz ↦ ?_⟩
  change ‖etaPeterssonNorm kappa theta z‖ ≤
    max M 0 * ‖z.im ^ (kappa / 2)‖
  have hzA : A ≤ z.im := (le_max_left A 0).trans hz
  have htailz : ‖Eta.generalizedEtaTail kappa theta z‖ ≤ M := htail z hzA
  have hM : ‖Eta.generalizedEtaTail kappa theta z‖ ≤ max M 0 :=
    htailz.trans (le_max_left M 0)
  have hexp :
      Real.exp (-2 * Real.pi * theta * z.im) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hnonneg : 0 ≤ 2 * Real.pi * theta * z.im :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) htheta.le) z.im_pos.le
    linarith
  simp only [etaPeterssonNorm]
  rw [Real.norm_of_nonneg
    (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg z.im_pos.le _)),
    Real.norm_of_nonneg (Real.rpow_nonneg z.im_pos.le _),
    Eta.generalizedEtaProduct_eq_leading_mul_tail, norm_mul, Complex.norm_exp]
  have hre :
      (2 * (Real.pi : ℂ) * Complex.I * theta * (z : ℂ)).re =
        -2 * Real.pi * theta * z.im := by
    norm_num [Complex.mul_re, Complex.mul_im]
  rw [hre]
  calc
    Real.exp (-2 * Real.pi * theta * z.im) *
          ‖Eta.generalizedEtaTail kappa theta z‖ * z.im ^ (kappa / 2) ≤
        1 * (max M 0) * z.im ^ (kappa / 2) := by
      gcongr
    _ = max M 0 * z.im ^ (kappa / 2) := by ring

/-- The Fricke transformation changes the imaginary part by the square norm of its
real-weight denominator. -/
theorem W4_im_eq_div_normSq_upperToRightHalfPlane (z : UpperHalfPlane) :
    (W4 z).im = z.im / Complex.normSq (upperToRightHalfPlane z) := by
  rw [← UpperHalfPlane.coe_im, W4_coe]
  simp [W4Complex, div_eq_mul_inv, Complex.inv_im, upperToRightHalfPlane,
    Complex.normSq_mul]
  ring

/-- The Petersson norm is also invariant under the level-four Fricke involution. -/
theorem etaPeterssonNorm_W4 (kappa theta : ℝ) (z : UpperHalfPlane) :
    etaPeterssonNorm kappa theta (W4 z) = etaPeterssonNorm kappa theta z := by
  rw [etaPeterssonNorm, etaPeterssonNorm, generalizedEtaProduct_W4,
    norm_mul, norm_rightHalfPower (upperToRightHalfPlane_mem z),
    W4_im_eq_div_normSq_upperToRightHalfPlane]
  have hcancel := norm_rpow_mul_im_div_normSq_rpow kappa z.im z.im_pos
    (upperToRightHalfPlane z) (rightHalfPlane_ne_zero (upperToRightHalfPlane_mem z))
  calc
    ‖upperToRightHalfPlane z‖ ^ kappa *
          ‖Eta.generalizedEtaProduct kappa theta z‖ *
        (z.im / Complex.normSq (upperToRightHalfPlane z)) ^ (kappa / 2) =
      ‖Eta.generalizedEtaProduct kappa theta z‖ *
        (‖upperToRightHalfPlane z‖ ^ kappa *
          (z.im / Complex.normSq (upperToRightHalfPlane z)) ^ (kappa / 2)) := by
      ring
    _ = _ := by rw [hcancel]

/-- A translated point scaled by one quarter, the coordinate appearing at the cusp zero. -/
def quarterTranslate (j : ℤ) (z : UpperHalfPlane) : UpperHalfPlane :=
  ⟨((j : ℂ) + (z : ℂ)) / 4, by
    norm_num [Complex.div_im, Complex.normSq]
    positivity⟩

@[simp]
theorem quarterTranslate_coe (j : ℤ) (z : UpperHalfPlane) :
    (quarterTranslate j z : ℂ) = ((j : ℂ) + (z : ℂ)) / 4 :=
  rfl

@[simp]
theorem quarterTranslate_im (j : ℤ) (z : UpperHalfPlane) :
    (quarterTranslate j z).im = z.im / 4 := by
  simp [quarterTranslate]

/-- Quarter-scaling after a fixed horizontal translation preserves approach to infinity. -/
theorem tendsto_quarterTranslate_atImInfty (j : ℤ) :
    Tendsto (quarterTranslate j) UpperHalfPlane.atImInfty UpperHalfPlane.atImInfty := by
  rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
  change Tendsto (fun z : UpperHalfPlane ↦ (quarterTranslate j z).im)
    (comap UpperHalfPlane.im atTop) atTop
  have hbase : Tendsto (fun z : UpperHalfPlane ↦ z.im)
      (comap UpperHalfPlane.im atTop) atTop := Filter.tendsto_comap
  simpa only [quarterTranslate_im, div_eq_mul_inv, mul_comm] using
    hbase.const_mul_atTop (by norm_num : (0 : ℝ) < 4⁻¹)

/-- The four width-zero coset representatives are Fricke transforms of quarter-scaled
translations. -/
theorem S_mul_T_zpow_smul_eq_W4_quarterTranslate (j : ℤ) (z : UpperHalfPlane) :
    (ModularGroup.S * T ^ j) • z = W4 (quarterTranslate j z) := by
  change (ModularGroup.S * ModularGroup.T ^ j) • z = W4 (quarterTranslate j z)
  apply UpperHalfPlane.ext
  rw [mul_smul, UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.modular_S_smul,
    W4_coe, quarterTranslate_coe]
  simp only [UpperHalfPlane.coe_vadd, W4Complex]
  push_cast
  field_simp

/-- At each of the four representatives above the cusp zero, the Petersson norm has the same
real-power Big-O bound as at infinity. -/
theorem etaPeterssonNorm_S_mul_T_zpow_isBigO_atImInfty
    (kappa theta : ℝ) (htheta : 0 < theta) (j : ℤ) :
    (fun z : UpperHalfPlane ↦
      etaPeterssonNorm kappa theta ((ModularGroup.S * T ^ j) • z))
      =O[UpperHalfPlane.atImInfty] fun z : UpperHalfPlane ↦ z.im ^ (kappa / 2) := by
  have hcomp := (etaPeterssonNorm_isBigO_atImInfty kappa theta htheta).comp_tendsto
    (tendsto_quarterTranslate_atImInfty j)
  change (fun z : UpperHalfPlane ↦ etaPeterssonNorm kappa theta (quarterTranslate j z))
      =O[UpperHalfPlane.atImInfty]
        fun z : UpperHalfPlane ↦ (quarterTranslate j z).im ^ (kappa / 2) at hcomp
  have hright :
      (fun z : UpperHalfPlane ↦ (quarterTranslate j z).im ^ (kappa / 2)) =
        fun z : UpperHalfPlane ↦ (4⁻¹ : ℝ) ^ (kappa / 2) * z.im ^ (kappa / 2) := by
    funext z
    rw [quarterTranslate_im, div_eq_mul_inv,
      Real.mul_rpow (by positivity : 0 ≤ (z.im : ℝ)) (by positivity : 0 ≤ (4⁻¹ : ℝ))]
    ring
  rw [hright] at hcomp
  refine hcomp.of_const_mul_right.congr_left ?_
  intro z
  rw [S_mul_T_zpow_smul_eq_W4_quarterTranslate, etaPeterssonNorm_W4]

/-- The matrix and eta-logarithm definitions of the half-cusp map agree. -/
theorem sigma_smul_eq_etaSigma (z : UpperHalfPlane) :
    sigma • z = Eta.sigma z := by
  apply UpperHalfPlane.ext
  rw [coe_sigma_smul, Eta.sigma_coe]
  rfl

/-- Imaginary-part formula for the selected half-cusp scaling matrix. -/
theorem sigma_smul_im (z : UpperHalfPlane) :
    (sigma • z).im = z.im / Complex.normSq (2 * (z : ℂ) + 1) := by
  rw [ModularGroup.im_smul_eq_div_normSq]
  change z.im / Complex.normSq (slDenom sigma z) = _
  rw [slDenom_apply]
  simp [sigma]

private theorem norm_exp_real_mul_of_exp_eq
    (kappa : ℝ) {L w : ℂ} (hw : w ≠ 0) (hL : Complex.exp L = w) :
    ‖Complex.exp ((kappa : ℂ) * L)‖ = ‖w‖ ^ kappa := by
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

/-- Exact Petersson-norm formula at the cusp `1 / 2`; the branch denominator cancels against
the transformed imaginary part. -/
theorem etaPeterssonNorm_sigma_eq (kappa theta : ℝ) (z : UpperHalfPlane) :
    etaPeterssonNorm kappa theta (sigma • z) =
      ‖cuspHalfLeadingConstant kappa theta‖ *
        Real.exp (-2 * Real.pi * cuspHalfOrder kappa theta * z.im) *
          ‖cuspHalfNormalizedTail kappa theta z‖ * z.im ^ (kappa / 2) := by
  have hdenom : 2 * (z : ℂ) + 1 ≠ 0 := by
    simpa only [Eta.cuspHalfDenominator_coe] using (Eta.cuspHalfDenominator z).ne_zero
  have hpower := norm_exp_real_mul_of_exp_eq kappa hdenom (exp_cuspHalfLog z)
  have hcancel := norm_rpow_mul_im_div_normSq_rpow kappa z.im z.im_pos
    (2 * (z : ℂ) + 1) hdenom
  rw [etaPeterssonNorm, sigma_smul_im, sigma_smul_eq_etaSigma,
    generalizedEtaProduct_sigma_factorization]
  simp only [norm_mul]
  rw [hpower, Complex.norm_exp]
  have hre :
      (2 * (Real.pi : ℂ) * Complex.I * (cuspHalfOrder kappa theta : ℂ) *
        (z : ℂ)).re = -2 * Real.pi * cuspHalfOrder kappa theta * z.im := by
    norm_num [Complex.mul_re, Complex.mul_im]
  rw [hre]
  calc
    ‖cuspHalfLeadingConstant kappa theta‖ * ‖2 * (z : ℂ) + 1‖ ^ kappa *
          Real.exp (-2 * Real.pi * cuspHalfOrder kappa theta * z.im) *
            ‖cuspHalfNormalizedTail kappa theta z‖ *
        (z.im / Complex.normSq (2 * (z : ℂ) + 1)) ^ (kappa / 2) =
      ‖cuspHalfLeadingConstant kappa theta‖ *
        Real.exp (-2 * Real.pi * cuspHalfOrder kappa theta * z.im) *
          ‖cuspHalfNormalizedTail kappa theta z‖ *
            (‖2 * (z : ℂ) + 1‖ ^ kappa *
              (z.im / Complex.normSq (2 * (z : ℂ) + 1)) ^ (kappa / 2)) := by
      ring
    _ = _ := by rw [hcancel]

/-- The half-cusp representative has the required real-power Big-O bound exactly when its
normalized order is nonnegative. -/
theorem etaPeterssonNorm_sigma_isBigO_atImInfty
    (kappa theta : ℝ) (hs : 0 ≤ cuspHalfOrder kappa theta) :
    (fun z : UpperHalfPlane ↦ etaPeterssonNorm kappa theta (sigma • z))
      =O[UpperHalfPlane.atImInfty] fun z : UpperHalfPlane ↦ z.im ^ (kappa / 2) := by
  rcases UpperHalfPlane.isBoundedAtImInfty_iff.mp
      (isBoundedAtImInfty_cuspHalfNormalizedTail kappa theta) with ⟨M, A, htail⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨‖cuspHalfLeadingConstant kappa theta‖ * max M 0, ?_⟩
  change {z : UpperHalfPlane |
    ‖etaPeterssonNorm kappa theta (sigma • z)‖ ≤
      (‖cuspHalfLeadingConstant kappa theta‖ * max M 0) *
        ‖z.im ^ (kappa / 2)‖} ∈ UpperHalfPlane.atImInfty
  rw [UpperHalfPlane.atImInfty_mem]
  refine ⟨max A 0, fun z hz ↦ ?_⟩
  change ‖etaPeterssonNorm kappa theta (sigma • z)‖ ≤
    (‖cuspHalfLeadingConstant kappa theta‖ * max M 0) *
      ‖z.im ^ (kappa / 2)‖
  have hzA : A ≤ z.im := (le_max_left A 0).trans hz
  have htailz : ‖cuspHalfNormalizedTail kappa theta z‖ ≤ M := htail z hzA
  have hM : ‖cuspHalfNormalizedTail kappa theta z‖ ≤ max M 0 :=
    htailz.trans (le_max_left M 0)
  have hexp :
      Real.exp (-2 * Real.pi * cuspHalfOrder kappa theta * z.im) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hnonneg : 0 ≤ 2 * Real.pi * cuspHalfOrder kappa theta * z.im :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hs) z.im_pos.le
    linarith
  have hFnonneg : 0 ≤ etaPeterssonNorm kappa theta (sigma • z) := by
    unfold etaPeterssonNorm
    positivity
  rw [Real.norm_of_nonneg hFnonneg,
    Real.norm_of_nonneg (Real.rpow_nonneg z.im_pos.le _), etaPeterssonNorm_sigma_eq]
  calc
    ‖cuspHalfLeadingConstant kappa theta‖ *
          Real.exp (-2 * Real.pi * cuspHalfOrder kappa theta * z.im) *
            ‖cuspHalfNormalizedTail kappa theta z‖ * z.im ^ (kappa / 2) ≤
        ‖cuspHalfLeadingConstant kappa theta‖ * 1 *
          (max M 0) * z.im ^ (kappa / 2) := by
      gcongr
    _ = (‖cuspHalfLeadingConstant kappa theta‖ * max M 0) *
        z.im ^ (kappa / 2) := by ring

/-- Every `SL₂(ℤ)` translate of the invariant Petersson norm has the same cusp Big-O
estimate.  Exhaustiveness comes from the concrete three-cusp classification. -/
theorem etaPeterssonNorm_translate_isBigO_atImInfty
    (kappa theta : ℝ) (htheta : 0 < theta) (hs : 0 ≤ cuspHalfOrder kappa theta)
    (g : SL(2, ℤ)) :
    (fun z : UpperHalfPlane ↦ etaPeterssonNorm kappa theta (g • z))
      =O[UpperHalfPlane.atImInfty] fun z : UpperHalfPlane ↦ z.im ^ (kappa / 2) := by
  by_cases hfour : (4 : ℤ) ∣ g 1 0
  · let gamma : Gamma0Four := ⟨g, (mem_Gamma0Four_iff g).2 hfour⟩
    refine (etaPeterssonNorm_isBigO_atImInfty kappa theta htheta).congr_left ?_
    intro z
    exact (etaPeterssonNorm_Gamma0Four kappa theta gamma z).symm
  by_cases htwo : (2 : ℤ) ∣ g 1 0
  · have hreducer := halfCuspReducer_mem_Gamma0Four g htwo hfour
    let gamma : Gamma0Four := ⟨(halfCuspReducer g)⁻¹, Gamma0Four.inv_mem hreducer⟩
    have hg : g = (gamma : SL(2, ℤ)) * sigma := by
      dsimp only [gamma]
      unfold halfCuspReducer
      group
    refine (etaPeterssonNorm_sigma_isBigO_atImInfty kappa theta hs).congr_left ?_
    intro z
    rw [hg, mul_smul, etaPeterssonNorm_Gamma0Four]
  · have hreducer := zeroCuspReducer_mem_Gamma0Four g htwo
    let j : ℤ := g 1 1 * g 1 0
    let gamma : Gamma0Four := ⟨(zeroCuspReducer g)⁻¹, Gamma0Four.inv_mem hreducer⟩
    have hg : g = (gamma : SL(2, ℤ)) * (ModularGroup.S * T ^ j) := by
      dsimp only [gamma, j]
      unfold zeroCuspReducer
      group
    refine
      (etaPeterssonNorm_S_mul_T_zpow_isBigO_atImInfty kappa theta htheta j).congr_left ?_
    intro z
    rw [hg]
    simpa only [mul_smul] using
      (etaPeterssonNorm_Gamma0Four kappa theta gamma
        ((ModularGroup.S * T ^ j) • z)).symm

/-- Fundamental-domain bound for the real-weight Petersson norm. -/
theorem exists_etaPeterssonNorm_bound
    (kappa theta : ℝ) (hkappa : 0 < kappa) (htheta : 0 < theta)
    (hs : 0 ≤ cuspHalfOrder kappa theta) :
    ∃ C : ℝ, ∀ z : UpperHalfPlane,
      ‖etaPeterssonNorm kappa theta z‖ ≤
        C * (max z.im (1 / z.im)) ^ (kappa / 2) := by
  apply ModularGroup.exists_bound_of_subgroup_invariant_of_isBigO
    (continuous_etaPeterssonNorm kappa theta) (by linarith : 0 ≤ kappa / 2)
    (etaPeterssonNorm_translate_isBigO_atImInfty kappa theta htheta hs)
    (Γ := Gamma0Four)
  intro g hg z
  exact etaPeterssonNorm_Gamma0Four kappa theta ⟨g, hg⟩ z

/-- Boundary growth on horizontal lines.  The exponent is the exact real weight `kappa`; the
later coefficient estimate rounds it up to the natural exponent two. -/
theorem exists_generalizedEtaProduct_low_height_bound
    (kappa theta : ℝ) (hkappa : 0 < kappa) (htheta : 0 < theta)
    (hs : 0 ≤ cuspHalfOrder kappa theta) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : UpperHalfPlane, z.im ≤ 1 →
      ‖Eta.generalizedEtaProduct kappa theta z‖ ≤ C * z.im ^ (-kappa) := by
  obtain ⟨C, hC⟩ := exists_etaPeterssonNorm_bound kappa theta hkappa htheta hs
  refine ⟨max C 0, le_max_right C 0, fun z hz ↦ ?_⟩
  have himax : max z.im (1 / z.im) = 1 / z.im := by
    rw [max_eq_right]
    apply (le_div_iff₀ z.im_pos).2
    nlinarith [mul_self_le_mul_self z.im_pos.le hz]
  have hbound := hC z
  rw [etaPeterssonNorm, Real.norm_of_nonneg
    (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg z.im_pos.le _)), himax] at hbound
  have hbound' :
      ‖Eta.generalizedEtaProduct kappa theta z‖ * z.im ^ (kappa / 2) ≤
        max C 0 * (1 / z.im) ^ (kappa / 2) :=
    hbound.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
      (Real.rpow_nonneg (by positivity) _))
  have hrpow :
      (1 / z.im) ^ (kappa / 2) =
        z.im ^ (-kappa) * z.im ^ (kappa / 2) := by
    rw [one_div, ← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_add z.im_pos]
    congr 1
    ring
  apply le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos z.im_pos (kappa / 2))
  calc
    ‖Eta.generalizedEtaProduct kappa theta z‖ * z.im ^ (kappa / 2) ≤
        max C 0 * (1 / z.im) ^ (kappa / 2) := hbound'
    _ = (max C 0 * z.im ^ (-kappa)) * z.im ^ (kappa / 2) := by
      rw [hrpow]
      ring

/-- Exact norm relation between the normalized tail and the shifted eta product. -/
theorem norm_generalizedEtaTail_eq_exp_mul_norm_product
    (kappa theta : ℝ) (z : UpperHalfPlane) :
    ‖Eta.generalizedEtaTail kappa theta z‖ =
      Real.exp (2 * Real.pi * theta * z.im) *
        ‖Eta.generalizedEtaProduct kappa theta z‖ := by
  have hre :
      (2 * (Real.pi : ℂ) * Complex.I * theta * (z : ℂ)).re =
        -2 * Real.pi * theta * z.im := by
    norm_num [Complex.mul_re, Complex.mul_im]
  have hprod :
      ‖Eta.generalizedEtaProduct kappa theta z‖ =
        Real.exp (-2 * Real.pi * theta * z.im) *
          ‖Eta.generalizedEtaTail kappa theta z‖ := by
    rw [Eta.generalizedEtaProduct_eq_leading_mul_tail, norm_mul, Complex.norm_exp, hre]
    rfl
  rw [hprod]
  rw [← mul_assoc, ← Real.exp_add]
  ring_nf
  simp

/-- Height used in horizontal-line coefficient inversion. -/
def etaCoefficientHeight (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1)

theorem etaCoefficientHeight_pos (n : ℕ) : 0 < etaCoefficientHeight n := by
  unfold etaCoefficientHeight
  positivity

theorem etaCoefficientHeight_le_one (n : ℕ) : etaCoefficientHeight n ≤ 1 := by
  unfold etaCoefficientHeight
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2
  norm_num

/-- Point on the coefficient-inversion horizontal line. -/
def etaCoefficientPoint (n : ℕ) (u : ℝ) : UpperHalfPlane :=
  ⟨(u : ℂ) + etaCoefficientHeight n * Complex.I, by
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_one,
      mul_zero]
    simpa using etaCoefficientHeight_pos n⟩

@[simp]
theorem etaCoefficientPoint_coe (n : ℕ) (u : ℝ) :
    (etaCoefficientPoint n u : ℂ) =
      (u : ℂ) + etaCoefficientHeight n * Complex.I :=
  rfl

@[simp]
theorem etaCoefficientPoint_im (n : ℕ) (u : ℝ) :
    (etaCoefficientPoint n u).im = etaCoefficientHeight n := by
  simp [etaCoefficientPoint]

@[fun_prop]
theorem continuous_etaCoefficientPoint (n : ℕ) :
    Continuous (etaCoefficientPoint n) := by
  unfold etaCoefficientPoint
  fun_prop

private theorem norm_inverse_qParam_pow_at_etaCoefficientPoint (n : ℕ) (u : ℝ) :
    ‖(Function.Periodic.qParam 1
        ((u : ℂ) + etaCoefficientHeight n * Complex.I) ^ n)⁻¹‖ =
      Real.exp (2 * Real.pi * n * etaCoefficientHeight n) := by
  rw [norm_inv, norm_pow, Function.Periodic.norm_qParam]
  simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
    Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_one,
    mul_zero, div_one]
  rw [← Real.exp_nat_mul, ← Real.exp_neg]
  congr 1
  ring

/-- A uniform quadratic bound obtained from the exact horizontal-line coefficient integral. -/
theorem exists_generalizedEtaCoeff_quadratic_bound
    (kappa theta : ℝ) (hkappa0 : 0 < kappa) (hkappa2 : kappa < 2)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hs : 0 ≤ cuspHalfOrder kappa theta) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖Eta.generalizedEtaCoeff kappa theta n‖ ≤ C * ((n : ℝ) + 1) ^ 2 := by
  obtain ⟨C, hC, hproduct⟩ :=
    exists_generalizedEtaProduct_low_height_bound kappa theta hkappa0 htheta0 hs
  refine ⟨Real.exp (2 * Real.pi) * C, mul_nonneg (Real.exp_pos _).le hC, fun n ↦ ?_⟩
  rw [Eta.generalizedEtaCoeff,
    UpperHalfPlane.qExpansion_coeff_eq_intervalIntegral one_pos
      (Eta.generalizedEtaTail_periodic_comp_ofComplex kappa theta)
      (Eta.mdifferentiable_generalizedEtaTail kappa theta)
      (Eta.isBoundedAtImInfty_generalizedEtaTail kappa theta) n
      (etaCoefficientHeight_pos n)]
  norm_num only [one_div, inv_one, one_mul, Complex.ofReal_one, UpperHalfPlane.coe_I]
  let G : ℝ → ℂ := fun u ↦
    (Function.Periodic.qParam 1
        ((u : ℂ) + etaCoefficientHeight n * Complex.I) ^ n)⁻¹ *
      Eta.generalizedEtaTail kappa theta (etaCoefficientPoint n u)
  change ‖∫ u in (0 : ℝ)..1, G u‖ ≤ _
  refine (intervalIntegral.norm_integral_le_integral_norm
    (f := G) (show (0 : ℝ) ≤ 1 by norm_num)).trans ?_
  let F : ℝ → ℝ := fun u ↦ ‖G u‖
  have hF (u : ℝ) :
      F u ≤ Real.exp (2 * Real.pi) * C * ((n : ℝ) + 1) ^ 2 := by
    have hratio : ((n : ℝ) + theta) * etaCoefficientHeight n ≤ 1 := by
      unfold etaCoefficientHeight
      rw [show ((n : ℝ) + theta) * (1 / ((n : ℝ) + 1)) =
        ((n : ℝ) + theta) / ((n : ℝ) + 1) by ring]
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2
      linarith
    have hexp :
        Real.exp (2 * Real.pi * ((n : ℝ) + theta) * etaCoefficientHeight n) ≤
          Real.exp (2 * Real.pi) := by
      rw [Real.exp_le_exp]
      have hpi : 0 ≤ 2 * Real.pi := mul_nonneg (by norm_num) Real.pi_pos.le
      nlinarith
    have hprod :
        ‖Eta.generalizedEtaProduct kappa theta (etaCoefficientPoint n u)‖ ≤
          C * etaCoefficientHeight n ^ (-kappa) := by
      simpa only [etaCoefficientPoint_im] using
        hproduct (etaCoefficientPoint n u) (by simpa using etaCoefficientHeight_le_one n)
    have hheightPow :
        etaCoefficientHeight n ^ (-kappa) = ((n : ℝ) + 1) ^ kappa := by
      unfold etaCoefficientHeight
      rw [one_div]
      simpa using
        (Real.rpow_neg_eq_inv_rpow ((n : ℝ) + 1) (-kappa)).symm
    have hbase : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      norm_num
    have hpow : ((n : ℝ) + 1) ^ kappa ≤ ((n : ℝ) + 1) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hbase hkappa2.le
    rw [Real.rpow_two] at hpow
    change
      ‖(Function.Periodic.qParam 1
          ((u : ℂ) + etaCoefficientHeight n * Complex.I) ^ n)⁻¹ *
        Eta.generalizedEtaTail kappa theta (etaCoefficientPoint n u)‖ ≤ _
    rw [norm_mul, norm_inverse_qParam_pow_at_etaCoefficientPoint,
      norm_generalizedEtaTail_eq_exp_mul_norm_product]
    rw [etaCoefficientPoint_im, ← mul_assoc, ← Real.exp_add]
    have hexponent :
        2 * Real.pi * (n : ℝ) * etaCoefficientHeight n +
            2 * Real.pi * theta * etaCoefficientHeight n =
          2 * Real.pi * ((n : ℝ) + theta) * etaCoefficientHeight n := by ring
    rw [hexponent]
    calc
      Real.exp (2 * Real.pi * ((n : ℝ) + theta) * etaCoefficientHeight n) *
          ‖Eta.generalizedEtaProduct kappa theta (etaCoefficientPoint n u)‖ ≤
        Real.exp (2 * Real.pi) *
          (C * etaCoefficientHeight n ^ (-kappa)) := by
            exact mul_le_mul hexp hprod (norm_nonneg _) (Real.exp_pos _).le
      _ = (Real.exp (2 * Real.pi) * C) * ((n : ℝ) + 1) ^ kappa := by
        rw [hheightPow]
        ring
      _ ≤ (Real.exp (2 * Real.pi) * C) * ((n : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg (Real.exp_pos _).le hC)
  change ∫ u in (0 : ℝ)..1, F u ≤ _
  refine (intervalIntegral.integral_mono (by positivity) ?_ ?_ hF).trans ?_
  · have hq : Continuous (fun u : ℝ ↦
        (Function.Periodic.qParam 1
          ((u : ℂ) + etaCoefficientHeight n * Complex.I) ^ n)⁻¹) := by
      fun_prop (disch := simp [Function.Periodic.qParam_ne_zero])
    have htail : Continuous (fun u : ℝ ↦
        Eta.generalizedEtaTail kappa theta (etaCoefficientPoint n u)) :=
      (Eta.mdifferentiable_generalizedEtaTail kappa theta).continuous.comp
        (continuous_etaCoefficientPoint n)
    have hG : Continuous G := by
      dsimp only [G]
      exact hq.mul htail
    have hFcont : Continuous F := by
      dsimp only [F]
      exact hG.norm
    exact hFcont.intervalIntegrable 0 1
  · exact continuous_const.intervalIntegrable _ _
  · simp [intervalIntegral.integral_const]

/-- The generalized eta-product coefficients have polynomial growth throughout the
roadmap parameter range. The proof uses the exact horizontal coefficient integral at
height `1 / (n + 1)` and gives a uniform quadratic bound. -/
theorem polynomialGrowth_generalizedEtaCoeff
    {kappa theta : ℝ} (hkappa0 : 0 < kappa) (hkappa2 : kappa < 2)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hs : 0 ≤ kappa / 2 - 2 * theta) :
    PolynomialGrowth (Eta.generalizedEtaCoeff kappa theta) := by
  have hs' : 0 ≤ cuspHalfOrder kappa theta := by
    simpa [cuspHalfOrder] using hs
  obtain ⟨C, hC, hbound⟩ :=
    exists_generalizedEtaCoeff_quadratic_bound kappa theta
      hkappa0 hkappa2 htheta0 htheta1 hs'
  exact PolynomialGrowth.of_bound hC hbound

end Modular

end

end MeyerProblem
