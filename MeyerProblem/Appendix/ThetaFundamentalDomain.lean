import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.MeasureTheory.Integral.Prod
import MeyerProblem.Appendix.ThetaGeometry

/-!
# The strict theta fundamental region and its hyperbolic volume

This module completes two geometric points left separate from the elementary theta-group
reduction argument.  First, it proves uniqueness in the strict region directly from the
mod-two description of the concrete group: a noncentral theta-group element cannot carry one
strict-region point to another.  The unavoidable exceptions are the two matrices `I` and
`-I`, which induce the same fractional-linear transformation.

Second, it relates the invariant `UpperHalfPlane.volume` of the closed region to its planar
hyperbolic-density integral.  Boundaries are retained in the set-theoretic definition but have
Lebesgue (and hence hyperbolic) measure zero.
-/

namespace MeyerProblem.Appendix

noncomputable section

open Complex Matrix Matrix.SpecialLinearGroup MeasureTheory Set
open scoped ENNReal MatrixGroups Pointwise _root_.Modular UpperHalfPlane

/-! ## The strict region and projective uniqueness -/

/-- The strict form of the classical theta region. -/
def thetaFundamentalDomainOpen : Set UpperHalfPlane :=
  {z | |z.re| < 1 ∧ 1 < ‖(z : ℂ)‖}

/-- Membership in the strict theta region, unfolded. -/
@[simp]
theorem mem_thetaFundamentalDomainOpen (z : UpperHalfPlane) :
    z ∈ thetaFundamentalDomainOpen ↔ |z.re| < 1 ∧ 1 < ‖(z : ℂ)‖ :=
  Iff.rfl

/-- The strict theta region is open. -/
theorem isOpen_thetaFundamentalDomainOpen : IsOpen thetaFundamentalDomainOpen := by
  exact (isOpen_lt (_root_.continuous_abs.comp UpperHalfPlane.continuous_re)
    continuous_const).inter
    (isOpen_lt continuous_const (continuous_norm.comp UpperHalfPlane.continuous_coe))

/-- The strict region lies in the topological interior of the closed region. -/
theorem thetaFundamentalDomainOpen_subset_interior :
    thetaFundamentalDomainOpen ⊆ interior thetaFundamentalDomain := by
  apply (subset_interior_iff_isOpen.mpr isOpen_thetaFundamentalDomainOpen).trans
  apply interior_mono
  intro z hz
  exact ⟨hz.1.le, hz.2.le⟩

/-- The two entries of a bottom row of a theta-group matrix cannot have the same absolute
value.  This is the exact arithmetic input needed in the Ford-region estimate. -/
theorem thetaGroup_bottomRow_abs_ne (gamma : SL(2, ℤ)) (hgamma : gamma ∈ ThetaGroup) :
    |gamma 1 0| ≠ |gamma 1 1| := by
  intro heq
  have hsquare : (gamma 1 0) ^ 2 = (gamma 1 1) ^ 2 := by
    calc
      (gamma 1 0) ^ 2 = |gamma 1 0| ^ 2 := (sq_abs (gamma 1 0)).symm
      _ = |gamma 1 1| ^ 2 := by rw [heq]
      _ = (gamma 1 1) ^ 2 := sq_abs (gamma 1 1)
  have hsquareMod := congrArg (fun n : ℤ ↦ (n : ZMod 2)) hsquare
  have hparity := (mem_thetaParitySubgroup gamma).mp
    (ThetaGroup_le_thetaParitySubgroup hgamma)
  rcases hparity with hI | hS
  · have hc0 := congr_fun₂ (congr_arg Subtype.val hI) 1 0
    have hd1 := congr_fun₂ (congr_arg Subtype.val hI) 1 1
    have hc : (gamma 1 0 : ZMod 2) = 0 := by
      simpa [thetaReductionModTwo, Matrix.SpecialLinearGroup.map_apply_coe] using hc0
    have hd : (gamma 1 1 : ZMod 2) = 1 := by
      simpa [thetaReductionModTwo, Matrix.SpecialLinearGroup.map_apply_coe] using hd1
    norm_num [Int.cast_pow, hc, hd] at hsquareMod
  · have hc1 := congr_fun₂ (congr_arg Subtype.val hS) 1 0
    have hd0 := congr_fun₂ (congr_arg Subtype.val hS) 1 1
    have hc : (gamma 1 0 : ZMod 2) = 1 := hc1.trans (by decide)
    have hd : (gamma 1 1 : ZMod 2) = 0 := hd0.trans (by decide)
    norm_num [Int.cast_pow, hc, hd] at hsquareMod

/-- The elementary Ford-circle estimate underlying uniqueness.  Opposite parity is used only
through the conclusion that `|c|` and `|d|` differ. -/
private theorem one_lt_fordDenominator
    (c d : ℤ) (x y : ℝ) (hc : c ≠ 0) (hcd : |c| ≠ |d|)
    (hx : |x| < 1) (hz : 1 < x ^ 2 + y ^ 2) :
    1 < (((c : ℝ) * x + d) ^ 2 + ((c : ℝ) * y) ^ 2) := by
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have hrad : (c : ℝ) ^ 2 < (c : ℝ) ^ 2 * (x ^ 2 + y ^ 2) := by
    exact (lt_mul_iff_one_lt_right (sq_pos_of_ne_zero hcR)).mpr hz
  have habsMul : |(c : ℝ) * d * x| ≤ |(c : ℝ) * d| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left hx.le (abs_nonneg ((c : ℝ) * d))
  have hcross : -|(c : ℝ) * d| ≤ (c : ℝ) * d * x := by
    exact (neg_le_neg habsMul).trans (neg_abs_le _)
  let e : ℤ := |c| - |d|
  have he : e ≠ 0 := sub_ne_zero.mpr hcd
  have hdiffZ : 1 ≤ |e| := by
    have hepos : 0 < |e| := abs_pos.mpr he
    omega
  let er : ℝ := |(c : ℝ)| - |(d : ℝ)|
  have her : (e : ℝ) = er := by simp [e, er, Int.cast_abs]
  have habsdiffR : (1 : ℝ) ≤ |er| := by
    have hcast : (1 : ℝ) ≤ ((|e| : ℤ) : ℝ) := by
      exact_mod_cast hdiffZ
    simpa [Int.cast_abs, her] using hcast
  have hdiffSq : (1 : ℝ) ≤ er ^ 2 := by
    nlinarith [sq_abs er]
  have hnormId :
      (((c : ℝ) * x + d) ^ 2 + ((c : ℝ) * y) ^ 2) =
        (c : ℝ) ^ 2 * (x ^ 2 + y ^ 2) + 2 * ((c : ℝ) * d * x) +
          (d : ℝ) ^ 2 := by ring
  have hdiffId :
      er ^ 2 = (c : ℝ) ^ 2 - 2 * |(c : ℝ) * d| + (d : ℝ) ^ 2 := by
    dsimp [er]
    rw [abs_mul]
    nlinarith [sq_abs (c : ℝ), sq_abs (d : ℝ)]
  rw [hnormId]
  nlinarith

/-- A nonzero lower-left entry gives a strictly large automorphy denominator throughout the
strict theta region. -/
theorem one_lt_normSq_denom_of_mem_thetaFundamentalDomainOpen
    (gamma : SL(2, ℤ)) (hgamma : gamma ∈ ThetaGroup) (z : UpperHalfPlane)
    (hz : z ∈ thetaFundamentalDomainOpen) (hc : gamma 1 0 ≠ 0) :
    1 < Complex.normSq (UpperHalfPlane.denom gamma z) := by
  have hzsq : 1 < z.re ^ 2 + z.im ^ 2 := by
    have hzsq' : 1 < Complex.normSq (z : ℂ) :=
      Complex.one_lt_normSq_iff.mpr hz.2
    simpa [Complex.normSq_apply, pow_two] using hzsq'
  have hford := one_lt_fordDenominator (gamma 1 0) (gamma 1 1) z.re z.im hc
    (thetaGroup_bottomRow_abs_ne gamma hgamma) hz.1 hzsq
  simpa [UpperHalfPlane.denom, Complex.normSq_apply, Complex.mul_re,
    Complex.mul_im, pow_two] using hford

/-- The missing unit translation is not an element of the theta group. -/
theorem T_not_mem_ThetaGroup : Modular.T ∉ ThetaGroup := by
  intro hT
  have hparity := (mem_thetaParitySubgroup Modular.T).mp
    (ThetaGroup_le_thetaParitySubgroup hT)
  rcases hparity with hI | hS
  · exact (by decide : thetaReductionModTwo Modular.T ≠ 1) hI
  · exact (by decide : thetaReductionModTwo Modular.T ≠
      thetaReductionModTwo ModularGroup.S) hS

/-- The inverse unit translation is likewise absent from the theta group. -/
theorem T_inv_not_mem_ThetaGroup : Modular.T⁻¹ ∉ ThetaGroup := by
  intro hT
  have hTin : Modular.T ∈ ThetaGroup := by
    simpa using ThetaGroup.inv_mem hT
  exact T_not_mem_ThetaGroup hTin

/-- If the lower-left entry vanishes, the matrix is a signed integral translation. -/
private theorem eq_T_zpow_or_neg_T_zpow_of_c_eq_zero
    (gamma : SL(2, ℤ)) (hc : gamma 1 0 = 0) :
    ∃ n : ℤ, gamma = Modular.T ^ n ∨ gamma = -(Modular.T ^ n) := by
  have had := gamma.det_coe
  replace had : gamma 0 0 * gamma 1 1 = 1 := by
    rw [Matrix.det_fin_two, hc] at had
    linarith
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' had with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · refine ⟨gamma 0 1, Or.inl ?_⟩
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Modular.coe_T_zpow, ha, hc, hd]
  · refine ⟨-(gamma 0 1), Or.inr ?_⟩
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Modular.coe_T_zpow, ha, hc, hd]

/-- **Strict-domain uniqueness.** If a theta-group element carries a point of the strict theta
region back into that region, then it is a central matrix.  The disjunction `gamma = I ∨
gamma = -I` is sharp because these two matrices have the same action on the upper half-plane. -/
theorem eq_one_or_neg_one_of_mem_thetaFundamentalDomainOpen
    (gamma : SL(2, ℤ)) (hgamma : gamma ∈ ThetaGroup) (z : UpperHalfPlane)
    (hz : z ∈ thetaFundamentalDomainOpen)
    (hgz : gamma • z ∈ thetaFundamentalDomainOpen) :
    gamma = 1 ∨ gamma = -1 := by
  have hc : gamma 1 0 = 0 := by
    by_contra hc
    have hforward : (gamma • z).im < z.im := by
      rw [ModularGroup.im_smul_eq_div_normSq]
      exact div_lt_self z.im_pos
        (one_lt_normSq_denom_of_mem_thetaFundamentalDomainOpen gamma hgamma z hz hc)
    have hcinv : gamma⁻¹ 1 0 ≠ 0 := by
      rw [Matrix.SpecialLinearGroup.coe_inv]
      simpa [Matrix.adjugate_fin_two] using hc
    have hbackward : (gamma⁻¹ • (gamma • z)).im < (gamma • z).im := by
      rw [ModularGroup.im_smul_eq_div_normSq]
      exact div_lt_self (gamma • z).im_pos
        (one_lt_normSq_denom_of_mem_thetaFundamentalDomainOpen gamma⁻¹
          (ThetaGroup.inv_mem hgamma) (gamma • z) hgz hcinv)
    simp only [inv_smul_smul] at hbackward
    linarith
  obtain ⟨n, hmat | hmat⟩ := eq_T_zpow_or_neg_T_zpow_of_c_eq_zero gamma hc
  all_goals
    have haction : gamma • z = Modular.T ^ n • z := by simp [hmat]
    have hre := hgz.1
    rw [haction] at hre
    have hreFormula : (Modular.T ^ n • z).re = z.re + n := by
      simpa [Modular.T] using ModularGroup.re_T_zpow_smul z n
    rw [hreFormula] at hre
    have hzre := abs_lt.mp hz.1
    have hgre := abs_lt.mp hre
    have hnlo : (-2 : ℝ) < n := by linarith
    have hnhi : (n : ℝ) < 2 := by linarith
    have hn : n = -1 ∨ n = 0 ∨ n = 1 := by
      have hnloZ : (-2 : ℤ) < n := by exact_mod_cast hnlo
      have hnhiZ : n < (2 : ℤ) := by exact_mod_cast hnhi
      omega
    rcases hn with rfl | rfl | rfl
    · exfalso
      apply T_inv_not_mem_ThetaGroup
      first
      | simpa [hmat] using hgamma
      | have := ThetaGroup.mul_mem negOne_mem_ThetaGroup hgamma
        simpa [hmat] using this
    · simp [hmat]
    · exfalso
      apply T_not_mem_ThetaGroup
      first
      | simpa [hmat] using hgamma
      | have := ThetaGroup.mul_mem negOne_mem_ThetaGroup hgamma
        simpa [hmat] using this

/-- Pointwise interior-disjointness, with precisely the projective kernel excluded. -/
theorem thetaFundamentalDomainOpen_disjoint_smul
    (gamma : SL(2, ℤ)) (hgamma : gamma ∈ ThetaGroup)
    (hcentral : gamma ≠ 1 ∧ gamma ≠ -1) :
    Disjoint thetaFundamentalDomainOpen (gamma • thetaFundamentalDomainOpen) := by
  rw [Set.disjoint_left]
  intro z hz hzsmul
  obtain ⟨w, hw, rfl⟩ := hzsmul
  have hwinv : gamma⁻¹ • (gamma • w) ∈ thetaFundamentalDomainOpen := by simpa using hw
  rcases eq_one_or_neg_one_of_mem_thetaFundamentalDomainOpen gamma⁻¹
      (ThetaGroup.inv_mem hgamma) (gamma • w) hz hwinv with hinv | hinv
  · exact hcentral.1 (inv_eq_one.mp hinv)
  · have hneg : gamma = -1 := by
      apply inv_injective
      simpa using hinv
    exact hcentral.2 hneg

/-! ## Transport of the invariant measure to planar coordinates -/

/-- The closed theta region in real planar coordinates.  Positivity of the second coordinate is
included because these coordinates come from the upper half-plane. -/
def thetaFundamentalDomainPlanar : Set (ℝ × ℝ) :=
  {p | 0 < p.2 ∧ |p.1| ≤ 1 ∧
    1 ≤ ‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖}

/-- The planar region is exactly the image obtained by first including the upper half-plane in
`Complex` and then taking real and imaginary parts. -/
theorem thetaFundamentalDomainPlanar_eq_image :
    thetaFundamentalDomainPlanar =
      Complex.measurableEquivRealProd '' ((↑) '' thetaFundamentalDomain) := by
  ext p
  constructor
  · rintro ⟨hpim, hpre, hnorm⟩
    let z : UpperHalfPlane :=
      ⟨{ re := p.1, im := p.2 }, hpim⟩
    refine ⟨(z : ℂ), ⟨z, ?_, rfl⟩, ?_⟩
    · refine ⟨hpre, ?_⟩
      have hcoe : (z : ℂ) = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [z]
      rw [hcoe]
      exact hnorm
    · simp [z]
  · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨z.im_pos, hz.1, ?_⟩
    have hcoe : (z : ℂ) = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    change 1 ≤ ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖
    rw [← hcoe]
    exact hz.2

/-- The planar theta region is Borel measurable. -/
theorem measurableSet_thetaFundamentalDomainPlanar :
    MeasurableSet thetaFundamentalDomainPlanar := by
  have hcomplex : Measurable (fun p : ℝ × ℝ ↦
      (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :=
    (Complex.measurable_ofReal.comp measurable_fst).add <|
      (Complex.measurable_ofReal.comp measurable_snd).mul measurable_const
  exact (measurableSet_lt measurable_const measurable_snd).inter <|
    (measurableSet_le measurable_fst.norm measurable_const).inter <|
      measurableSet_le measurable_const hcomplex.norm

/-- The hyperbolic density in real planar coordinates, as an `ENNReal` integrand. -/
def thetaHyperbolicDensity (p : ℝ × ℝ) : ℝ≥0∞ :=
  ↑((1 / ‖p.2‖₊) ^ 2 : NNReal)

/-- The planar hyperbolic density is measurable. -/
theorem measurable_thetaHyperbolicDensity : Measurable thetaHyperbolicDensity := by
  unfold thetaHyperbolicDensity
  fun_prop

/-- **Measure transport.** The invariant upper-half-plane volume of the closed theta region is
the planar Lebesgue integral of `dx dy / y²` over its exact real-coordinate image. -/
theorem volume_thetaFundamentalDomain_eq_planar_lintegral :
    volume thetaFundamentalDomain =
      ∫⁻ p in thetaFundamentalDomainPlanar, thetaHyperbolicDensity p := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  have htransport :=
    (Complex.volume_preserving_equiv_real_prod.symm).setLIntegral_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding
      (fun z : ℂ ↦ ↑((1 / ‖z.im‖₊) ^ 2 : NNReal))
      thetaFundamentalDomainPlanar
  have himage : Complex.measurableEquivRealProd.symm '' thetaFundamentalDomainPlanar =
      (↑) '' thetaFundamentalDomain := by
    rw [thetaFundamentalDomainPlanar_eq_image]
    exact Complex.measurableEquivRealProd.toEquiv.symm_image_image _
  rw [himage] at htransport
  simpa [thetaHyperbolicDensity] using htransport.symm

/-- The vertical fibre of the exact planar theta region above a real coordinate. -/
def thetaFundamentalDomainVerticalFiber (x : ℝ) : Set ℝ :=
  {y | (x, y) ∈ thetaFundamentalDomainPlanar}

/-- Each vertical fibre of the planar theta region is measurable. -/
theorem measurableSet_thetaFundamentalDomainVerticalFiber (x : ℝ) :
    MeasurableSet (thetaFundamentalDomainVerticalFiber x) := by
  exact measurableSet_thetaFundamentalDomainPlanar.preimage
    (measurable_const.prodMk measurable_id)

/-- Tonelli's theorem turns the planar volume formula into a literal iterated hyperbolic-density
integral over the vertical fibres of the theta region. -/
theorem volume_thetaFundamentalDomain_eq_iterated_lintegral :
    volume thetaFundamentalDomain =
      ∫⁻ x : ℝ, ∫⁻ y : ℝ in thetaFundamentalDomainVerticalFiber x,
        thetaHyperbolicDensity (x, y) := by
  rw [volume_thetaFundamentalDomain_eq_planar_lintegral]
  rw [← lintegral_indicator measurableSet_thetaFundamentalDomainPlanar]
  rw [Measure.volume_eq_prod ℝ ℝ]
  rw [lintegral_prod]
  · congr with x
    rw [← lintegral_indicator (measurableSet_thetaFundamentalDomainVerticalFiber x)]
    rfl
  · exact (measurable_thetaHyperbolicDensity.indicator
      measurableSet_thetaFundamentalDomainPlanar).aemeasurable

end

end MeyerProblem.Appendix
