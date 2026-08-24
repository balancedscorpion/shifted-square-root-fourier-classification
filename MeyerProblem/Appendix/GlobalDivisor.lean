import MeyerProblem.Appendix.CuspBoundary
import MeyerProblem.Appendix.ThetaFundamentalDomain

/-!
# Compact support of the theta-domain divisor

The two normalized cusp limits are nonzero.  This module extracts the uniform zero-free cusp
neighbourhoods that are needed before the local compact divisors can be assembled into the global
quotient divisor.  No compactification or Green formula is assumed here.
-/

namespace MeyerProblem.Appendix

noncomputable section

open Complex Filter
open scoped MatrixGroups UpperHalfPlane

/-! ## The cusp-one inverse chart -/

@[simp]
theorem denom_sigmaOne_inv (z : UpperHalfPlane) :
    UpperHalfPlane.denom (sigmaOne⁻¹ : SL(2, ℤ)) z = 1 - (z : ℂ) := by
  rw [ModularGroup.denom_apply]
  simp
  ring

/-- The imaginary part in the inverse cusp-one chart. -/
theorem sigmaOne_inv_smul_im (z : UpperHalfPlane) :
    ((sigmaOne⁻¹ : SL(2, ℤ)) • z).im =
      z.im / Complex.normSq (1 - (z : ℂ)) := by
  rw [ModularGroup.im_smul_eq_div_normSq, denom_sigmaOne_inv]

/-- On the right half of the strict theta region the cusp-one denominator is quadratically small
in the height. -/
theorem normSq_one_sub_lt_two_mul_im_sq
    (z : UpperHalfPlane)
    (hz : z ∈ (thetaFundamentalDomainOpen : Set UpperHalfPlane))
    (hre : 0 ≤ z.re) :
    Complex.normSq (1 - (z : ℂ)) < 2 * z.im ^ 2 := by
  have hz' := (mem_thetaFundamentalDomainOpen z).mp hz
  have hnorm : 1 < Complex.normSq (z : ℂ) :=
    Complex.one_lt_normSq_iff.mpr hz'.2
  have hrelt : z.re < 1 := (abs_lt.mp hz'.1).2
  rw [Complex.normSq_apply] at hnorm ⊢
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at hnorm
  simp only [sub_re, one_re, UpperHalfPlane.coe_re, sub_im, one_im,
    UpperHalfPlane.coe_im, zero_sub]
  nlinarith [mul_nonneg hre (sub_nonneg.mpr hrelt.le)]

/-- On the left half, translation by two gives the analogous cusp-one denominator estimate. -/
theorem normSq_neg_one_sub_lt_two_mul_im_sq
    (z : UpperHalfPlane)
    (hz : z ∈ (thetaFundamentalDomainOpen : Set UpperHalfPlane))
    (hre : z.re ≤ 0) :
    Complex.normSq (-1 - (z : ℂ)) < 2 * z.im ^ 2 := by
  have hz' := (mem_thetaFundamentalDomainOpen z).mp hz
  have hnorm : 1 < Complex.normSq (z : ℂ) :=
    Complex.one_lt_normSq_iff.mpr hz'.2
  have hrelt : -1 < z.re := (abs_lt.mp hz'.1).1
  rw [Complex.normSq_apply] at hnorm ⊢
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at hnorm
  simp only [sub_re, neg_re, one_re, UpperHalfPlane.coe_re, sub_im, neg_im,
    one_im, UpperHalfPlane.coe_im]
  nlinarith [mul_nonneg (neg_nonneg.mpr hre) (by linarith : 0 ≤ 1 + z.re)]

/-- Closed-region version of the right cusp-one denominator estimate.  Equality can occur at the
elliptic point `i`, which is why the strict inequality from the open region becomes `≤`. -/
theorem normSq_one_sub_le_two_mul_im_sq
    (z : UpperHalfPlane) (hz : z ∈ thetaFundamentalDomain)
    (hre : 0 ≤ z.re) :
    Complex.normSq (1 - (z : ℂ)) ≤ 2 * z.im ^ 2 := by
  have hnorm : 1 ≤ Complex.normSq (z : ℂ) :=
    Complex.one_le_normSq_iff.mpr hz.2
  have hrele : z.re ≤ 1 := (abs_le.mp hz.1).2
  rw [Complex.normSq_apply] at hnorm ⊢
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at hnorm
  simp only [sub_re, one_re, UpperHalfPlane.coe_re, sub_im, one_im,
    UpperHalfPlane.coe_im, zero_sub]
  nlinarith [mul_nonneg hre (sub_nonneg.mpr hrele)]

/-- Closed-region version of the left cusp-one denominator estimate. -/
theorem normSq_neg_one_sub_le_two_mul_im_sq
    (z : UpperHalfPlane) (hz : z ∈ thetaFundamentalDomain)
    (hre : z.re ≤ 0) :
    Complex.normSq (-1 - (z : ℂ)) ≤ 2 * z.im ^ 2 := by
  have hnorm : 1 ≤ Complex.normSq (z : ℂ) :=
    Complex.one_le_normSq_iff.mpr hz.2
  have hrege : -1 ≤ z.re := (abs_le.mp hz.1).1
  rw [Complex.normSq_apply] at hnorm ⊢
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at hnorm
  simp only [sub_re, neg_re, one_re, UpperHalfPlane.coe_re, sub_im, neg_im,
    one_im, UpperHalfPlane.coe_im]
  nlinarith [mul_nonneg (neg_nonneg.mpr hre) (by linarith : 0 ≤ 1 + z.re)]

/-- Imaginary part of the translated inverse cusp-one chart used on the left half. -/
theorem sigmaOne_inv_T_sq_smul_im (z : UpperHalfPlane) :
    ((sigmaOne⁻¹ : SL(2, ℤ)) • (Modular.T ^ 2 • z)).im =
      z.im / Complex.normSq (-1 - (z : ℂ)) := by
  rw [sigmaOne_inv_smul_im, T_sq_smul, UpperHalfPlane.vadd_im]
  congr 2
  rw [UpperHalfPlane.coe_vadd]
  push_cast
  ring

/-- A sufficiently low point in the right half of the strict domain is sufficiently high in the
inverse cusp-one chart. -/
theorem le_sigmaOne_inv_smul_im_of_im_le
    (z : UpperHalfPlane)
    (hz : z ∈ (thetaFundamentalDomainOpen : Set UpperHalfPlane))
    (hre : 0 ≤ z.re) {B : ℝ} (hB : 0 < B)
    (him : z.im ≤ 1 / (2 * B)) :
    B ≤ ((sigmaOne⁻¹ : SL(2, ℤ)) • z).im := by
  rw [sigmaOne_inv_smul_im]
  have hden := normSq_one_sub_lt_two_mul_im_sq z hz hre
  have hdenpos : 0 < Complex.normSq (1 - (z : ℂ)) := by
    apply Complex.normSq_pos.mpr
    intro hzero
    have himzero := congrArg Complex.im hzero
    simp at himzero
    linarith [z.im_pos]
  apply (le_div_iff₀ hdenpos).2
  have htwoB : 0 < 2 * B := mul_pos (by norm_num) hB
  have hheight := (le_div_iff₀ htwoB).mp him
  nlinarith [z.im_pos]

/-- The corresponding low-height estimate on the translated left half. -/
theorem le_sigmaOne_inv_T_sq_smul_im_of_im_le
    (z : UpperHalfPlane)
    (hz : z ∈ (thetaFundamentalDomainOpen : Set UpperHalfPlane))
    (hre : z.re ≤ 0) {B : ℝ} (hB : 0 < B)
    (him : z.im ≤ 1 / (2 * B)) :
    B ≤ ((sigmaOne⁻¹ : SL(2, ℤ)) • (Modular.T ^ 2 • z)).im := by
  rw [sigmaOne_inv_T_sq_smul_im]
  have hden := normSq_neg_one_sub_lt_two_mul_im_sq z hz hre
  have hdenpos : 0 < Complex.normSq (-1 - (z : ℂ)) := by
    apply Complex.normSq_pos.mpr
    intro hzero
    have himzero := congrArg Complex.im hzero
    simp at himzero
    linarith [z.im_pos]
  apply (le_div_iff₀ hdenpos).2
  have htwoB : 0 < 2 * B := mul_pos (by norm_num) hB
  have hheight := (le_div_iff₀ htwoB).mp him
  nlinarith [z.im_pos]

/-- Closed-region form of the right cusp-one height estimate. -/
theorem le_sigmaOne_inv_smul_im_of_im_le_closed
    (z : UpperHalfPlane) (hz : z ∈ thetaFundamentalDomain)
    (hre : 0 ≤ z.re) {B : ℝ} (hB : 0 < B)
    (him : z.im ≤ 1 / (2 * B)) :
    B ≤ ((sigmaOne⁻¹ : SL(2, ℤ)) • z).im := by
  rw [sigmaOne_inv_smul_im]
  have hden := normSq_one_sub_le_two_mul_im_sq z hz hre
  have hdenpos : 0 < Complex.normSq (1 - (z : ℂ)) := by
    apply Complex.normSq_pos.mpr
    intro hzero
    have himzero := congrArg Complex.im hzero
    simp at himzero
    linarith [z.im_pos]
  apply (le_div_iff₀ hdenpos).2
  have htwoB : 0 < 2 * B := mul_pos (by norm_num) hB
  have hheight := (le_div_iff₀ htwoB).mp him
  nlinarith [z.im_pos]

/-- Closed-region form of the translated left cusp-one height estimate. -/
theorem le_sigmaOne_inv_T_sq_smul_im_of_im_le_closed
    (z : UpperHalfPlane) (hz : z ∈ thetaFundamentalDomain)
    (hre : z.re ≤ 0) {B : ℝ} (hB : 0 < B)
    (him : z.im ≤ 1 / (2 * B)) :
    B ≤ ((sigmaOne⁻¹ : SL(2, ℤ)) • (Modular.T ^ 2 • z)).im := by
  rw [sigmaOne_inv_T_sq_smul_im]
  have hden := normSq_neg_one_sub_le_two_mul_im_sq z hz hre
  have hdenpos : 0 < Complex.normSq (-1 - (z : ℂ)) := by
    apply Complex.normSq_pos.mpr
    intro hzero
    have himzero := congrArg Complex.im hzero
    simp at himzero
    linarith [z.im_pos]
  apply (le_div_iff₀ hdenpos).2
  have htwoB : 0 < 2 * B := mul_pos (by norm_num) hB
  have hheight := (le_div_iff₀ htwoB).mp him
  nlinarith [z.im_pos]

/-- A nonzero theta form has no zeros sufficiently high in the infinity chart. -/
theorem exists_im_ge_thetaInfinityPeriodicPart_ne_zero
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) :
    ∃ A : ℝ, ∀ z : UpperHalfPlane, A ≤ z.im →
      thetaInfinityPeriodicPart f z ≠ 0 := by
  have hlead := tendsto_thetaInfinityLeadingNormalized f hf
  have hevent : ∀ᶠ z in UpperHalfPlane.atImInfty,
      thetaInfinityPeriodicPart f z /
          Function.Periodic.qParam 2 (z : ℂ) ^ firstNonzeroIndex f hf ≠ 0 :=
    hlead.eventually_ne (coeff_firstNonzeroIndex_ne_zero f hf)
  have hmem : {z : UpperHalfPlane |
      thetaInfinityPeriodicPart f z /
          Function.Periodic.qParam 2 (z : ℂ) ^ firstNonzeroIndex f hf ≠ 0} ∈
      UpperHalfPlane.atImInfty := hevent
  rw [UpperHalfPlane.atImInfty_mem] at hmem
  obtain ⟨A, hA⟩ := hmem
  refine ⟨A, fun z hz hzero ↦ ?_⟩
  have hquot : thetaInfinityPeriodicPart f z /
      Function.Periodic.qParam 2 (z : ℂ) ^ firstNonzeroIndex f hf = 0 := by
    rw [hzero, zero_div]
  exact hA z hz hquot

/-- A nonzero theta form itself has no zeros sufficiently high at infinity. -/
theorem exists_im_ge_thetaRescaledFun_ne_zero
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) :
    ∃ A : ℝ, ∀ z : UpperHalfPlane, A ≤ z.im →
      thetaRescaledFun f z ≠ 0 := by
  obtain ⟨A, hA⟩ := exists_im_ge_thetaInfinityPeriodicPart_ne_zero f hf
  refine ⟨A, fun z hz hzero ↦ ?_⟩
  have hperiodic : thetaInfinityPeriodicPart f z ≠ 0 := hA z hz
  rw [thetaRescaledFun_eq_infinityLeading_mul] at hzero
  exact hperiodic ((mul_eq_zero.mp hzero).resolve_left (Complex.exp_ne_zero _))

/-- The branch-corrected cusp-one form is uniformly zero-free sufficiently high in its chart. -/
theorem exists_im_ge_thetaCuspOnePeriodicPart_ne_zero
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    ∃ A : ℝ, ∀ z : UpperHalfPlane, A ≤ z.im →
      thetaCuspOnePeriodicPart f delta z ≠ 0 := by
  have hlead := tendsto_thetaCuspOneLeadingNormalized
    f hf delta hkappa htheta hepsilon
  have hevent : ∀ᶠ z in UpperHalfPlane.atImInfty,
      thetaCuspOnePeriodicPart f delta z /
          Function.Periodic.qParam 1 (z : ℂ) ^
            thetaCuspOneLeadingIndex f delta ≠ 0 :=
    hlead.eventually_ne
      (thetaCuspOneLeadingCoefficient_ne_zero
        f hf delta hkappa htheta hepsilon)
  have hmem : {z : UpperHalfPlane |
      thetaCuspOnePeriodicPart f delta z /
          Function.Periodic.qParam 1 (z : ℂ) ^
            thetaCuspOneLeadingIndex f delta ≠ 0} ∈
      UpperHalfPlane.atImInfty := hevent
  rw [UpperHalfPlane.atImInfty_mem] at hmem
  obtain ⟨A, hA⟩ := hmem
  refine ⟨A, fun z hz hzero ↦ ?_⟩
  have hquot : thetaCuspOnePeriodicPart f delta z /
      Function.Periodic.qParam 1 (z : ℂ) ^
        thetaCuspOneLeadingIndex f delta = 0 := by
    rw [hzero, zero_div]
  exact hA z hz hquot

/-- The original rescaled form is zero-free in a sufficiently high cusp-one scaling chart. -/
theorem exists_im_ge_thetaRescaledFun_sigmaOne_ne_zero
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    ∃ A : ℝ, ∀ z : UpperHalfPlane, A ≤ z.im →
      thetaRescaledFun f (sigmaOne • z) ≠ 0 := by
  obtain ⟨A, hA⟩ := exists_im_ge_thetaCuspOnePeriodicPart_ne_zero
    f hf delta hkappa htheta hepsilon
  refine ⟨A, fun z hz hzero ↦ ?_⟩
  have hperiodic := hA z hz
  have hscaled : thetaCuspOneScaledFun f z = 0 := by
    rw [thetaCuspOneScaledFun_apply]
    exact mul_eq_zero_of_right _ hzero
  apply hperiodic
  rw [thetaCuspOnePeriodicPart_apply, hscaled, mul_zero]

/-! ## Zero confinement in the strict theta region -/

/-- Cusp-one holomorphy gives a uniform zero-free lower-height neighbourhood on both ends of the
strict theta region.  The left end is first paired with the right by `T²`. -/
theorem exists_zeroFree_lower_thetaFundamentalDomainOpen
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    ∃ Y₀ : ℝ, 0 < Y₀ ∧
      ∀ z : UpperHalfPlane, z ∈ thetaFundamentalDomainOpen →
        z.im ≤ Y₀ → thetaRescaledFun f z ≠ 0 := by
  obtain ⟨A, hA⟩ := exists_im_ge_thetaRescaledFun_sigmaOne_ne_zero
    f hf delta hkappa htheta hepsilon
  let B : ℝ := max A 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right A 1)
  refine ⟨1 / (2 * B), by positivity, ?_⟩
  intro z hz him
  rcases le_total 0 z.re with hre | hre
  · have hheight : A ≤ ((sigmaOne⁻¹ : SL(2, ℤ)) • z).im :=
      (le_max_left A 1).trans
        (le_sigmaOne_inv_smul_im_of_im_le z hz hre hB him)
    have hchart := hA ((sigmaOne⁻¹ : SL(2, ℤ)) • z) hheight
    simpa only [← mul_smul, mul_inv_cancel, one_smul] using hchart
  · have hheight : A ≤
        ((sigmaOne⁻¹ : SL(2, ℤ)) • (Modular.T ^ 2 • z)).im :=
      (le_max_left A 1).trans
        (le_sigmaOne_inv_T_sq_smul_im_of_im_le z hz hre hB him)
    have hchart := hA
      ((sigmaOne⁻¹ : SL(2, ℤ)) • (Modular.T ^ 2 • z)) hheight
    have htranslated : thetaRescaledFun f (Modular.T ^ 2 • z) ≠ 0 := by
      simpa only [← mul_smul, ← mul_assoc, mul_inv_cancel, one_mul, one_smul]
        using hchart
    intro hzero
    apply htranslated
    rw [thetaRescaledFun_T_sq, hzero, mul_zero]

/-- A nonzero form is uniformly zero-free above some height in the strict theta region. -/
theorem exists_zeroFree_upper_thetaFundamentalDomainOpen
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) :
    ∃ Y₁ : ℝ, 0 < Y₁ ∧
      ∀ z : UpperHalfPlane, z ∈ thetaFundamentalDomainOpen →
        Y₁ ≤ z.im → thetaRescaledFun f z ≠ 0 := by
  obtain ⟨A, hA⟩ := exists_im_ge_thetaRescaledFun_ne_zero f hf
  refine ⟨max A 1, lt_of_lt_of_le zero_lt_one (le_max_right A 1), ?_⟩
  intro z _ hz
  exact hA z ((le_max_left A 1).trans hz)

/-- The zeros represented by points of the strict theta region.  Boundary orbits are deliberately
not folded into this set; they require the quotient-side identification in the global Green step. -/
def thetaStrictInteriorZeroSet
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) : Set ℂ :=
  {z | 0 < z.im ∧ |z.re| < 1 ∧ 1 < ‖z‖ ∧ thetaComplexRescaledFun f z = 0}

/-- The two zero-free cusp neighbourhoods confine every strict-domain zero to one compact
positive-height truncation. -/
theorem exists_truncation_containing_thetaStrictInteriorZeroSet
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    ∃ Y₀ Y₁ : ℝ, 0 < Y₀ ∧ 0 < Y₁ ∧
      thetaStrictInteriorZeroSet f ⊆ closedTruncatedThetaDomain Y₀ Y₁ := by
  obtain ⟨Y₀, hY₀, hlower⟩ :=
    exists_zeroFree_lower_thetaFundamentalDomainOpen
      f hf delta hkappa htheta hepsilon
  obtain ⟨Y₁, hY₁, hupper⟩ :=
    exists_zeroFree_upper_thetaFundamentalDomainOpen f hf
  refine ⟨Y₀, Y₁, hY₀, hY₁, ?_⟩
  intro z hz
  let uz : UpperHalfPlane := ⟨z, hz.1⟩
  have huz : uz ∈ thetaFundamentalDomainOpen := by
    exact (mem_thetaFundamentalDomainOpen uz).mpr ⟨hz.2.1, hz.2.2.1⟩
  have hzero : thetaRescaledFun f uz = 0 := by
    rw [← thetaComplexRescaledFun_coe]
    change thetaComplexRescaledFun f z = 0
    exact hz.2.2.2
  have himLower : Y₀ ≤ z.im := by
    by_contra hnot
    exact (hlower uz huz (le_of_not_ge hnot)) hzero
  have himUpper : z.im ≤ Y₁ := by
    by_contra hnot
    exact (hupper uz huz (le_of_not_ge hnot)) hzero
  exact ⟨hz.2.1.le, hz.2.2.1.le, himLower, himUpper⟩

/-- There are only finitely many zeros represented in the strict theta region.  This is the
compactness input for a future quotient divisor and punctured Green formula. -/
theorem finite_thetaStrictInteriorZeroSet
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    (thetaStrictInteriorZeroSet f).Finite := by
  obtain ⟨Y₀, Y₁, hY₀, _hY₁, hsubset⟩ :=
    exists_truncation_containing_thetaStrictInteriorZeroSet
      f hf delta hkappa htheta hepsilon
  exact (finite_zeroSet_closedTruncatedThetaDomain f hf hY₀).subset fun z hz ↦
    ⟨hsubset hz, hz.2.2.2⟩

/-! ## Closed-region zero confinement -/

/-- The cusp-one expansion is zero-free near both lower ends of the closed theta region.  This
version includes the paired vertical and unit-circle boundary, so it can be used before passing to
projective zero orbits. -/
theorem exists_zeroFree_lower_thetaFundamentalDomain
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    ∃ Y₀ : ℝ, 0 < Y₀ ∧
      ∀ z : UpperHalfPlane, z ∈ thetaFundamentalDomain →
        z.im ≤ Y₀ → thetaRescaledFun f z ≠ 0 := by
  obtain ⟨A, hA⟩ := exists_im_ge_thetaRescaledFun_sigmaOne_ne_zero
    f hf delta hkappa htheta hepsilon
  let B : ℝ := max A 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right A 1)
  refine ⟨1 / (2 * B), by positivity, ?_⟩
  intro z hz him
  rcases le_total 0 z.re with hre | hre
  · have hheight : A ≤ ((sigmaOne⁻¹ : SL(2, ℤ)) • z).im :=
      (le_max_left A 1).trans
        (le_sigmaOne_inv_smul_im_of_im_le_closed z hz hre hB him)
    have hchart := hA ((sigmaOne⁻¹ : SL(2, ℤ)) • z) hheight
    simpa only [← mul_smul, mul_inv_cancel, one_smul] using hchart
  · have hheight : A ≤
        ((sigmaOne⁻¹ : SL(2, ℤ)) • (Modular.T ^ 2 • z)).im :=
      (le_max_left A 1).trans
        (le_sigmaOne_inv_T_sq_smul_im_of_im_le_closed z hz hre hB him)
    have hchart := hA
      ((sigmaOne⁻¹ : SL(2, ℤ)) • (Modular.T ^ 2 • z)) hheight
    have htranslated : thetaRescaledFun f (Modular.T ^ 2 • z) ≠ 0 := by
      simpa only [← mul_smul, ← mul_assoc, mul_inv_cancel, one_mul, one_smul]
        using hchart
    intro hzero
    apply htranslated
    rw [thetaRescaledFun_T_sq, hzero, mul_zero]

/-- A nonzero form is uniformly zero-free above some height on the closed theta region. -/
theorem exists_zeroFree_upper_thetaFundamentalDomain
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) :
    ∃ Y₁ : ℝ, 0 < Y₁ ∧
      ∀ z : UpperHalfPlane, z ∈ thetaFundamentalDomain →
        Y₁ ≤ z.im → thetaRescaledFun f z ≠ 0 := by
  obtain ⟨A, hA⟩ := exists_im_ge_thetaRescaledFun_ne_zero f hf
  refine ⟨max A 1, lt_of_lt_of_le zero_lt_one (le_max_right A 1), ?_⟩
  intro z _ hz
  exact hA z ((le_max_left A 1).trans hz)

/-- All zeros represented in the closed theta region, including the identified boundary. -/
def thetaClosedInteriorZeroSet
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) : Set ℂ :=
  {z | 0 < z.im ∧ |z.re| ≤ 1 ∧ 1 ≤ ‖z‖ ∧ thetaComplexRescaledFun f z = 0}

/-- Both cusp expansions confine every closed-region zero to one compact positive-height
truncation. -/
theorem exists_truncation_containing_thetaClosedInteriorZeroSet
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    ∃ Y₀ Y₁ : ℝ, 0 < Y₀ ∧ 0 < Y₁ ∧
      thetaClosedInteriorZeroSet f ⊆ closedTruncatedThetaDomain Y₀ Y₁ := by
  obtain ⟨Y₀, hY₀, hlower⟩ :=
    exists_zeroFree_lower_thetaFundamentalDomain
      f hf delta hkappa htheta hepsilon
  obtain ⟨Y₁, hY₁, hupper⟩ :=
    exists_zeroFree_upper_thetaFundamentalDomain f hf
  refine ⟨Y₀, Y₁, hY₀, hY₁, ?_⟩
  intro z hz
  let uz : UpperHalfPlane := ⟨z, hz.1⟩
  have huz : uz ∈ thetaFundamentalDomain := ⟨hz.2.1, hz.2.2.1⟩
  have hzero : thetaRescaledFun f uz = 0 := by
    rw [← thetaComplexRescaledFun_coe]
    exact hz.2.2.2
  have himLower : Y₀ ≤ z.im := by
    by_contra hnot
    exact (hlower uz huz (le_of_not_ge hnot)) hzero
  have himUpper : z.im ≤ Y₁ := by
    by_contra hnot
    exact (hupper uz huz (le_of_not_ge hnot)) hzero
  exact ⟨hz.2.1, hz.2.2.1, himLower, himUpper⟩

/-- The closed-region zero set is finite.  Boundary pairing is deliberately postponed to the
projective quotient, where it becomes literal equality rather than half-open bookkeeping. -/
theorem finite_thetaClosedInteriorZeroSet
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    (thetaClosedInteriorZeroSet f).Finite := by
  obtain ⟨Y₀, Y₁, hY₀, _hY₁, hsubset⟩ :=
    exists_truncation_containing_thetaClosedInteriorZeroSet
      f hf delta hkappa htheta hepsilon
  exact (finite_zeroSet_closedTruncatedThetaDomain f hf hY₀).subset fun z hz ↦
    ⟨hsubset hz, hz.2.2.2⟩

end

end MeyerProblem.Appendix
