import MeyerProblem.Appendix.CompactifiedThetaDivisor
import MeyerProblem.Appendix.ThetaBoundary
import MeyerProblem.Appendix.ThetaArgumentPrinciple
import TauCeti.Analysis.Contour.Winding.CrossingAngleSum
import TauCeti.Analysis.Contour.Winding.Integer
import TauCeti.Analysis.Contour.Winding.LocallyConstant
import TauCeti.Analysis.Contour.Winding.UnboundedComponent
import TauCeti.Analysis.Contour.Winding.Number.Basic
import TauCeti.Analysis.Contour.Winding.Number.Concat
import TauCeti.Analysis.Contour.Winding.Number.Homotopy
import TauCeti.Analysis.Contour.Winding.Number.Partition
import TauCeti.Analysis.Contour.Winding.Number.Reparam
import TauCeti.Analysis.Contour.Winding.Proximity
import TauCeti.Analysis.Contour.LogDerivFTC
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Topology.Circle.Metric

/-!
# Winding weights and orbit bookkeeping for the theta boundary

This file connects the pointwise winding weights of the six-piece theta contour with the
projective divisor on the theta quotient.  The set-theoretic bridge is a half-open version of the
closed theta fundamental region: the right vertical edge is discarded in favour of the left one,
and the right half of the unit arc is discarded in favour of its inverse on the left.  Thus every
projective orbit has exactly one representative, including the fixed elliptic representative `i`.

No result in this file uses the principal classification theorem or modular rigidity.
-/

namespace MeyerProblem.Appendix

noncomputable section

open Complex Filter MeasureTheory Set Topology
open TauCeti.Contour
open scoped MatrixGroups UpperHalfPlane

/-! ## A half-open fundamental region -/

/-- A half-open theta region selecting the left member of each paired boundary orbit. -/
def thetaHalfOpenFundamentalDomain : Set UpperHalfPlane :=
  {z | z ∈ thetaFundamentalDomain ∧ z.re < 1 ∧
    (1 < ‖(z : ℂ)‖ ∨ z.re ≤ 0)}

theorem thetaHalfOpenFundamentalDomain_subset :
    thetaHalfOpenFundamentalDomain ⊆ thetaFundamentalDomain :=
  fun _ hz ↦ hz.1

@[simp]
theorem mem_thetaHalfOpenFundamentalDomain (z : UpperHalfPlane) :
    z ∈ thetaHalfOpenFundamentalDomain ↔
      z ∈ thetaFundamentalDomain ∧ z.re < 1 ∧
        (1 < ‖(z : ℂ)‖ ∨ z.re ≤ 0) :=
  Iff.rfl

theorem UpperHalfPlane.I_mem_thetaHalfOpenFundamentalDomain :
    UpperHalfPlane.I ∈ thetaHalfOpenFundamentalDomain := by
  norm_num [thetaHalfOpenFundamentalDomain, thetaFundamentalDomain]

/-! The equality case in the Ford estimate.  This is the boundary analogue of the strict
estimate in `ThetaFundamentalDomain`: equality can occur only for inversion on the unit arc. -/

private theorem one_le_fordDenominator_closed
    (c d : ℤ) (x y : ℝ) (hc : c ≠ 0) (hcd : |c| ≠ |d|)
    (hx : |x| ≤ 1) (hz : 1 ≤ x ^ 2 + y ^ 2) :
    1 ≤ (((c : ℝ) * x + d) ^ 2 + ((c : ℝ) * y) ^ 2) := by
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have hrad : (c : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 * (x ^ 2 + y ^ 2) := by
    exact le_mul_of_one_le_right (sq_nonneg (c : ℝ)) hz
  have habsMul : |(c : ℝ) * d * x| ≤ |(c : ℝ) * d| := by
    rw [abs_mul]
    simpa [mul_assoc] using
      mul_le_mul_of_nonneg_left hx (abs_nonneg ((c : ℝ) * d))
  have hcross : -|(c : ℝ) * d| ≤ (c : ℝ) * d * x :=
    (neg_le_neg habsMul).trans (neg_abs_le _)
  let e : ℤ := |c| - |d|
  have he : e ≠ 0 := sub_ne_zero.mpr hcd
  have hdiffZ : 1 ≤ |e| := by
    have : 0 < |e| := abs_pos.mpr he
    omega
  let er : ℝ := |(c : ℝ)| - |(d : ℝ)|
  have her : (e : ℝ) = er := by simp [e, er, Int.cast_abs]
  have habsdiffR : (1 : ℝ) ≤ |er| := by
    have hcast : (1 : ℝ) ≤ ((|e| : ℤ) : ℝ) := by exact_mod_cast hdiffZ
    simpa [Int.cast_abs, her] using hcast
  have hdiffSq : (1 : ℝ) ≤ er ^ 2 := by nlinarith [sq_abs er]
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

private theorem right_entry_eq_zero_of_fordDenominator_eq_one
    (c d : ℤ) (x y : ℝ) (hc : c ≠ 0) (hcd : |c| ≠ |d|)
    (hx : |x| ≤ 1) (hy : 0 < y) (hz : 1 ≤ x ^ 2 + y ^ 2)
    (heq : (((c : ℝ) * x + d) ^ 2 + ((c : ℝ) * y) ^ 2) = 1) :
    d = 0 ∧ x ^ 2 + y ^ 2 = 1 := by
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have hnorm : x ^ 2 + y ^ 2 = 1 := by
    apply le_antisymm
    · by_contra hnot
      have hgt : 1 < x ^ 2 + y ^ 2 := lt_of_not_ge hnot
      have hrad : (c : ℝ) ^ 2 < (c : ℝ) ^ 2 * (x ^ 2 + y ^ 2) :=
        (lt_mul_iff_one_lt_right (sq_pos_of_ne_zero hcR)).mpr hgt
      have habsMul : |(c : ℝ) * d * x| ≤ |(c : ℝ) * d| := by
        rw [abs_mul]
        simpa [mul_assoc] using
          mul_le_mul_of_nonneg_left hx (abs_nonneg ((c : ℝ) * d))
      have hcross : -|(c : ℝ) * d| ≤ (c : ℝ) * d * x :=
        (neg_le_neg habsMul).trans (neg_abs_le _)
      let e : ℤ := |c| - |d|
      have he : e ≠ 0 := sub_ne_zero.mpr hcd
      have hdiffZ : 1 ≤ |e| := by
        have : 0 < |e| := abs_pos.mpr he
        omega
      let er : ℝ := |(c : ℝ)| - |(d : ℝ)|
      have her : (e : ℝ) = er := by simp [e, er, Int.cast_abs]
      have habsdiffR : (1 : ℝ) ≤ |er| := by
        have hcast : (1 : ℝ) ≤ ((|e| : ℤ) : ℝ) := by exact_mod_cast hdiffZ
        simpa [Int.cast_abs, her] using hcast
      have hdiffSq : (1 : ℝ) ≤ er ^ 2 := by nlinarith [sq_abs er]
      have hdiffId :
          er ^ 2 = (c : ℝ) ^ 2 - 2 * |(c : ℝ) * d| + (d : ℝ) ^ 2 := by
        dsimp [er]
        rw [abs_mul]
        nlinarith [sq_abs (c : ℝ), sq_abs (d : ℝ)]
      have hnormId :
          (((c : ℝ) * x + d) ^ 2 + ((c : ℝ) * y) ^ 2) =
            (c : ℝ) ^ 2 * (x ^ 2 + y ^ 2) + 2 * ((c : ℝ) * d * x) +
              (d : ℝ) ^ 2 := by ring
      nlinarith [heq, hnormId]
    · exact hz
  have hxlt : |x| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith
  have hxlt' := abs_lt.mp hxlt
  have hcdzero : (c : ℝ) * d = 0 := by
    by_contra hne
    have hne' : |(c : ℝ) * d| > 0 := abs_pos.mpr hne
    have hcrossStrict : -|(c : ℝ) * d| < (c : ℝ) * d * x := by
      rcases le_total 0 ((c : ℝ) * d) with hpos | hneg
      · rw [abs_of_nonneg hpos]
        have hp : 0 < (c : ℝ) * d := lt_of_le_of_ne hpos (Ne.symm hne)
        have hmul := mul_lt_mul_of_pos_left hxlt'.1 hp
        nlinarith
      · rw [abs_of_nonpos hneg]
        have hp : (c : ℝ) * d < 0 := lt_of_le_of_ne hneg hne
        have hmul := mul_lt_mul_of_neg_left hxlt'.2 hp
        nlinarith
    let e : ℤ := |c| - |d|
    have he : e ≠ 0 := sub_ne_zero.mpr hcd
    have hdiffZ : 1 ≤ |e| := by
      have : 0 < |e| := abs_pos.mpr he
      omega
    let er : ℝ := |(c : ℝ)| - |(d : ℝ)|
    have her : (e : ℝ) = er := by simp [e, er, Int.cast_abs]
    have habsdiffR : (1 : ℝ) ≤ |er| := by
      have hcast : (1 : ℝ) ≤ ((|e| : ℤ) : ℝ) := by exact_mod_cast hdiffZ
      simpa [Int.cast_abs, her] using hcast
    have hdiffSq : (1 : ℝ) ≤ er ^ 2 := by nlinarith [sq_abs er]
    have hdiffId :
        er ^ 2 = (c : ℝ) ^ 2 - 2 * |(c : ℝ) * d| + (d : ℝ) ^ 2 := by
      dsimp [er]
      rw [abs_mul]
      nlinarith [sq_abs (c : ℝ), sq_abs (d : ℝ)]
    have hnormId :
        (((c : ℝ) * x + d) ^ 2 + ((c : ℝ) * y) ^ 2) =
          (c : ℝ) ^ 2 * (x ^ 2 + y ^ 2) + 2 * ((c : ℝ) * d * x) +
            (d : ℝ) ^ 2 := by ring
    nlinarith [heq, hnormId]
  have hd : d = 0 := by
    rcases mul_eq_zero.mp hcdzero with hc0 | hd0
    · exact (hcR hc0).elim
    · exact_mod_cast hd0
  exact ⟨hd, hnorm⟩

private theorem eq_T_zpow_or_neg_T_zpow_of_c_eq_zero_closed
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

/-- A theta transformation cannot identify two distinct points of the selected half-open region. -/
theorem eq_of_ThetaGroup_smul_mem_thetaHalfOpenFundamentalDomain
    (gamma : SL(2, ℤ)) (hgamma : gamma ∈ ThetaGroup)
    (z : UpperHalfPlane) (hz : z ∈ thetaHalfOpenFundamentalDomain)
    (hgz : gamma • z ∈ thetaHalfOpenFundamentalDomain) :
    gamma • z = z := by
  by_cases hc : gamma 1 0 = 0
  · obtain ⟨n, hmat | hmat⟩ := eq_T_zpow_or_neg_T_zpow_of_c_eq_zero_closed gamma hc
    all_goals
      have haction : gamma • z = Modular.T ^ n • z := by simp [hmat]
      have hre := hgz.1.1
      rw [haction] at hre
      have hreFormula : (Modular.T ^ n • z).re = z.re + n := by
        simpa [Modular.T] using ModularGroup.re_T_zpow_smul z n
      rw [hreFormula] at hre
      have hzlo := (thetaFundamentalDomain_re_bounds hz.1).1
      have hzhi := hz.2.1
      have hrelo : -1 ≤ z.re + (n : ℝ) := (abs_le.mp hre).1
      have hrehi : z.re + (n : ℝ) < 1 := by
        rw [← hreFormula, ← haction]
        exact hgz.2.1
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
        | have hneg := ThetaGroup.mul_mem negOne_mem_ThetaGroup hgamma
          simpa [hmat] using hneg
      · simpa [haction]
      · exfalso
        apply T_not_mem_ThetaGroup
        first
        | simpa [hmat] using hgamma
        | have hneg := ThetaGroup.mul_mem negOne_mem_ThetaGroup hgamma
          simpa [hmat] using hneg
  · let w : UpperHalfPlane := gamma • z
    have hw : w ∈ thetaHalfOpenFundamentalDomain := hgz
    have hdenGe : 1 ≤ Complex.normSq (UpperHalfPlane.denom gamma z) := by
      have hford := one_le_fordDenominator_closed (gamma 1 0) (gamma 1 1)
        z.re z.im hc (thetaGroup_bottomRow_abs_ne gamma hgamma) hz.1.1
        (by
          have hzNorm := hz.1.2
          simpa [Complex.normSq_apply, pow_two] using
            Complex.one_le_normSq_iff.mpr hzNorm)
      simpa [UpperHalfPlane.denom, Complex.normSq_apply, Complex.mul_re,
        Complex.mul_im, pow_two] using hford
    have hcinv : gamma⁻¹ 1 0 ≠ 0 := by
      rw [Matrix.SpecialLinearGroup.coe_inv]
      simpa [Matrix.adjugate_fin_two] using hc
    have hdenInvGe : 1 ≤ Complex.normSq (UpperHalfPlane.denom
        (Matrix.SpecialLinearGroup.mapGL ℝ (gamma⁻¹)) w) := by
      have hford := one_le_fordDenominator_closed (gamma⁻¹ 1 0) (gamma⁻¹ 1 1)
        w.re w.im hcinv
        (thetaGroup_bottomRow_abs_ne gamma⁻¹ (ThetaGroup.inv_mem hgamma)) hw.1.1
        (by
          have hwNorm := hw.1.2
          simpa [Complex.normSq_apply, pow_two] using
            Complex.one_le_normSq_iff.mpr hwNorm)
      have hcast (m : ℤ) : algebraMap ℤ ℝ m = (m : ℝ) := rfl
      simpa only [UpperHalfPlane.denom, Complex.normSq_apply, Complex.mul_re,
        Complex.mul_im, pow_two, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
        Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
        Matrix.map_apply, Int.coe_castRingHom, ofReal_mul, ofReal_add,
        ofReal_re, ofReal_im, mul_re, mul_im, add_re, add_im, zero_mul,
        sub_zero, add_zero, mul_zero, UpperHalfPlane.coe_re,
        UpperHalfPlane.coe_im, hcast] using hford
    have himForward : w.im = z.im / Complex.normSq (UpperHalfPlane.denom gamma z) := by
      exact ModularGroup.im_smul_eq_div_normSq gamma z
    have himBackward : z.im = w.im /
        Complex.normSq (UpperHalfPlane.denom
          (Matrix.SpecialLinearGroup.mapGL ℝ (gamma⁻¹)) w) := by
      have h := ModularGroup.im_smul_eq_div_normSq gamma⁻¹ w
      have hinv : gamma⁻¹ • w = z := by simp [w]
      rw [hinv] at h
      exact h
    have hdenEq : Complex.normSq (UpperHalfPlane.denom gamma z) = 1 := by
      have hpos := UpperHalfPlane.normSq_denom_pos gamma z.im_ne_zero
      have hposInv := UpperHalfPlane.normSq_denom_pos gamma⁻¹ w.im_ne_zero
      field_simp at himForward himBackward
      have hzw : w.im ≤ z.im := by
        have := mul_le_mul_of_nonneg_left hdenGe w.im_pos.le
        nlinarith
      have hwz : z.im ≤ w.im := by
        have := mul_le_mul_of_nonneg_left hdenInvGe z.im_pos.le
        nlinarith
      have himEq : w.im = z.im := le_antisymm hzw hwz
      nlinarith [w.im_pos]
    have hdenExpanded :
        (((gamma 1 0 : ℤ) : ℝ) * z.re + gamma 1 1) ^ 2 +
          (((gamma 1 0 : ℤ) : ℝ) * z.im) ^ 2 = 1 := by
      simpa [UpperHalfPlane.denom, Complex.normSq_apply, Complex.mul_re,
        Complex.mul_im, pow_two] using hdenEq
    obtain ⟨hd, hznormSq⟩ := right_entry_eq_zero_of_fordDenominator_eq_one
      (gamma 1 0) (gamma 1 1) z.re z.im hc
      (thetaGroup_bottomRow_abs_ne gamma hgamma) hz.1.1 z.im_pos
      (by
        have hzNorm := hz.1.2
        simpa [Complex.normSq_apply, pow_two] using Complex.one_le_normSq_iff.mpr hzNorm)
      hdenExpanded
    have hznorm : ‖(z : ℂ)‖ = 1 := by
      rw [Complex.norm_def, show Complex.normSq (z : ℂ) = 1 by
        simpa [Complex.normSq_apply, pow_two] using hznormSq]
      norm_num
    have hzre_nonpos : z.re ≤ 0 := by
      rcases hz.2.2 with hgt | hle
      · exact absurd (hznorm ▸ hgt) (lt_irrefl 1)
      · exact hle
    have hdet := gamma.det_coe
    rw [Matrix.det_fin_two, hd] at hdet
    have hbc : gamma 0 1 * gamma 1 0 = -1 := by linarith
    have hcOne : gamma 1 0 = 1 ∨ gamma 1 0 = -1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one' hbc with h | h
      · exact Or.inr h.2
      · exact Or.inl h.2
    have hb : gamma 0 1 = -(gamma 1 0) := by
      rcases hcOne with hcOne | hcOne <;> rw [hcOne] at hbc ⊢ <;> norm_num at hbc ⊢ <;>
        omega
    let n : ℤ := gamma 0 0 * gamma 1 0
    have hactionCoe : (w : ℂ) = (n : ℂ) - ((z : ℂ))⁻¹ := by
      have hcoe := UpperHalfPlane.coe_smul_of_det_pos
        (g := Matrix.SpecialLinearGroup.mapGL ℝ gamma) (by simp) z
      change (w : ℂ) = _ at hcoe
      have hcoe' : (w : ℂ) =
          ((((gamma 0 0 : ℤ) : ℂ) * (z : ℂ) + gamma 0 1) /
            (((gamma 1 0 : ℤ) : ℂ) * (z : ℂ) + gamma 1 1)) := by
        have hcast (m : ℤ) : algebraMap ℤ ℝ m = (m : ℝ) := rfl
        have hbase := hcoe
        simp only [UpperHalfPlane.num, UpperHalfPlane.denom,
          Matrix.SpecialLinearGroup.mapGL_coe_matrix,
          Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
          Matrix.map_apply, Int.coe_castRingHom, hcast] at hbase
        simpa only [Complex.ofReal_intCast] using hbase
      rw [hcoe']
      rw [hd]
      push_cast
      rcases hcOne with hcOne | hcOne
      · rw [hcOne] at hb ⊢
        norm_num at hb ⊢
        rw [hb]
        dsimp [n]
        push_cast
        field_simp [z.ne_zero]
        rw [hcOne]
        ring
      · rw [hcOne] at hb ⊢
        norm_num at hb ⊢
        rw [hb]
        dsimp [n]
        push_cast
        field_simp [z.ne_zero]
        rw [hcOne]
        ring
    have himEq : w.im = z.im := by rw [himForward, hdenEq, div_one]
    have haEven : Even (gamma 0 0) := by
      have hparity := (mem_thetaParitySubgroup gamma).mp
        (ThetaGroup_le_thetaParitySubgroup hgamma)
      rcases hparity with hI | hS
      · have hd1 := congr_fun₂ (congr_arg Subtype.val hI) 1 1
        have hcast : (gamma 1 1 : ZMod 2) = 1 := by
          simpa [thetaReductionModTwo, Matrix.SpecialLinearGroup.map_apply_coe] using hd1
        rw [hd] at hcast
        norm_num at hcast
      · have ha0 := congr_fun₂ (congr_arg Subtype.val hS) 0 0
        have hcast : (gamma 0 0 : ZMod 2) = 0 := by
          simpa [thetaReductionModTwo, Matrix.SpecialLinearGroup.map_apply_coe] using ha0
        exact ZMod.intCast_eq_zero_iff_even.mp hcast
    have hnEven : Even n := by
      dsimp [n]
      exact haEven.mul_right _
    have hreInv : ((z : ℂ)⁻¹).re = z.re := by
      simp [Complex.inv_re, show Complex.normSq (z : ℂ) = 1 by
        simpa [Complex.normSq_apply, pow_two] using hznormSq]
    have hreAction : w.re = (n : ℝ) - z.re := by
      have := congrArg Complex.re hactionCoe
      simpa [hreInv] using this
    have hnzero : n = 0 := by
      have hzre_gt_neg_one : -1 < z.re := by nlinarith [z.im_pos, hznormSq]
      have hnlo : (-2 : ℝ) < n := by
        linarith [(thetaFundamentalDomain_re_bounds hw.1).1]
      have hnhi : (n : ℝ) < 1 := by linarith [hw.2.1, hzre_nonpos]
      have hnloZ : (-2 : ℤ) < n := by exact_mod_cast hnlo
      have hnhiZ : n < (1 : ℤ) := by exact_mod_cast hnhi
      rcases hnEven with ⟨m, hm⟩
      omega
    have hwNorm : ‖(w : ℂ)‖ = 1 := by
      rw [hactionCoe, hnzero]
      norm_num
      simpa [hznorm] using (norm_inv (z : ℂ))
    have hwre_nonpos : w.re ≤ 0 := by
      rcases hw.2.2 with hgt | hle
      · exact absurd (hwNorm ▸ hgt) (lt_irrefl 1)
      · exact hle
    have hzre : z.re = 0 := by
      rw [hnzero] at hreAction
      norm_num at hreAction
      linarith
    change w = z
    apply UpperHalfPlane.ext
    apply Complex.ext
    · exact hreAction.trans (by simp [hnzero, hzre])
    · exact himEq

/-- Translation by `-2` takes the right vertical edge of the closed region to its selected left
edge. -/
private theorem neg_two_vadd_mem_thetaHalfOpen_of_re_eq_one
    (z : UpperHalfPlane) (hz : z ∈ thetaFundamentalDomain) (hre : z.re = 1) :
    (-2 : ℝ) +ᵥ z ∈ thetaHalfOpenFundamentalDomain := by
  have hcoe : (((-2 : ℝ) +ᵥ z : UpperHalfPlane) : ℂ) = (z : ℂ) - 2 := by
    simp [UpperHalfPlane.coe_vadd]
    ring
  have hre' : ((-2 : ℝ) +ᵥ z : UpperHalfPlane).re = -1 := by
    norm_num [UpperHalfPlane.vadd_re, hre]
  have hnorm : ‖(((-2 : ℝ) +ᵥ z : UpperHalfPlane) : ℂ)‖ = ‖(z : ℂ)‖ := by
    rw [hcoe]
    rw [Complex.norm_def, Complex.norm_def]
    congr 1
    simp [Complex.normSq_apply, hre]
    ring
  refine ⟨⟨?_, ?_⟩, by linarith, Or.inr (by linarith)⟩
  · rw [hre']
    norm_num
  · rw [hnorm]
    exact hz.2

private theorem thetaInversion_re_of_norm_eq_one
    (z : UpperHalfPlane) (hnorm : ‖(z : ℂ)‖ = 1) :
    (thetaInversion z).re = -z.re := by
  have hnormSq : Complex.normSq (z : ℂ) = 1 := by
    rw [← Complex.sq_norm, hnorm]
    norm_num
  change (-((z : ℂ)⁻¹)).re = -z.re
  simp [Complex.inv_re, hnormSq]

/-- Inversion takes the right half of the unit arc to the selected left half. -/
private theorem thetaInversion_mem_thetaHalfOpen_of_norm_eq_one_of_re_pos
    (z : UpperHalfPlane) (hnorm : ‖(z : ℂ)‖ = 1) (hre : 0 < z.re) :
    thetaInversion z ∈ thetaHalfOpenFundamentalDomain := by
  have hmem := thetaInversion_unit_arc_mem hnorm
  have hre' := thetaInversion_re_of_norm_eq_one z hnorm
  refine ⟨hmem, by linarith, Or.inr (by linarith)⟩

/-- Every projective theta orbit has a representative in the half-open theta region. -/
theorem exists_thetaInteriorOrbit_eq_of_mem_thetaHalfOpenFundamentalDomain
    (z : UpperHalfPlane) :
    ∃ w : UpperHalfPlane,
      w ∈ thetaHalfOpenFundamentalDomain ∧ thetaInteriorOrbit w = thetaInteriorOrbit z := by
  obtain ⟨gamma, hgamma, hz⟩ :=
    exists_ThetaGroup_smul_mem_thetaFundamentalDomain z
  let w₀ : UpperHalfPlane := gamma • z
  have hw₀ : w₀ ∈ thetaFundamentalDomain := hz
  have horbit₀ : thetaInteriorOrbit w₀ = thetaInteriorOrbit z := by
    let g : thetaProjectiveGroup :=
      ⟨thetaActionHom gamma, by
        change thetaActionHom gamma ∈ ThetaGroup.map thetaActionHom
        exact Subgroup.mem_map.mpr ⟨gamma, hgamma, rfl⟩⟩
    have hgz : g • z = w₀ := rfl
    rw [← hgz, thetaInteriorOrbit_smul]
  rcases eq_or_lt_of_le (thetaFundamentalDomain_re_bounds hw₀).2 with hre | hre
  · let w : UpperHalfPlane := (-2 : ℝ) +ᵥ w₀
    refine ⟨w, neg_two_vadd_mem_thetaHalfOpen_of_re_eq_one w₀ hw₀ hre, ?_⟩
    let g : thetaProjectiveGroup :=
      ⟨thetaActionHom ((Modular.T ^ 2)⁻¹), by
        change thetaActionHom ((Modular.T ^ 2)⁻¹) ∈ ThetaGroup.map thetaActionHom
        exact Subgroup.mem_map.mpr
          ⟨(Modular.T ^ 2)⁻¹, ThetaGroup.inv_mem (T_sq_mem_ThetaGroup), rfl⟩⟩
    have hgw : g • w₀ = w := by
      change (Modular.T ^ 2)⁻¹ • w₀ = (-2 : ℝ) +ᵥ w₀
      simpa [inv_smul_eq_iff] using
        (show Modular.T ^ 2 • ((-2 : ℝ) +ᵥ w₀) = w₀ by
          rw [T_sq_smul]
          simp).symm
    rw [← hgw, thetaInteriorOrbit_smul, horbit₀]
  · rcases eq_or_lt_of_le hw₀.2 with hnorm | hnorm
    · rcases le_or_gt w₀.re 0 with hleft | hright
      · exact ⟨w₀, ⟨hw₀, hre, Or.inr hleft⟩, horbit₀⟩
      · refine ⟨thetaInversion w₀,
          thetaInversion_mem_thetaHalfOpen_of_norm_eq_one_of_re_pos
            w₀ hnorm.symm hright, ?_⟩
        let g : thetaProjectiveGroup := thetaSProjectiveElement
        have hgw : g • w₀ = thetaInversion w₀ := by
          change thetaSProjective w₀ = thetaInversion w₀
          exact thetaSProjective_apply w₀
        rw [← hgw, thetaInteriorOrbit_smul, horbit₀]
    · exact ⟨w₀, ⟨hw₀, hre, Or.inl hnorm⟩, horbit₀⟩

/-- Projective theta orbits have at most one representative in the half-open theta region. -/
theorem thetaInteriorOrbit_injOn_thetaHalfOpenFundamentalDomain :
    Set.InjOn thetaInteriorOrbit thetaHalfOpenFundamentalDomain := by
  intro z hz w hw hzw
  have hrel : MulAction.orbitRel thetaProjectiveGroup UpperHalfPlane z w :=
    Quotient.exact hzw
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hrel
  have gmem := g.property
  change (g : Equiv.Perm UpperHalfPlane) ∈ ThetaGroup.map thetaActionHom at gmem
  rw [Subgroup.mem_map] at gmem
  obtain ⟨gamma, hgamma, hmap⟩ := gmem
  have hgammaPoint : gamma • w = z := by
    rw [← hg]
    change gamma • w = (g : Equiv.Perm UpperHalfPlane) w
    rw [← hmap]
    rfl
  have hfixed := eq_of_ThetaGroup_smul_mem_thetaHalfOpenFundamentalDomain
    gamma hgamma w hw (by simpa only [hgammaPoint] using hz)
  exact hgammaPoint.symm.trans hfixed

/-! ## Half-open zero representatives -/

/-- Zeros represented in the half-open theta region. -/
def thetaHalfOpenInteriorZeros
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) : Set UpperHalfPlane :=
  {z | z ∈ thetaHalfOpenFundamentalDomain ∧ thetaRescaledFun f z = 0}

theorem finite_thetaHalfOpenInteriorZeros
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    (thetaHalfOpenInteriorZeros f).Finite := by
  exact (finite_thetaClosedInteriorZeros f hf delta hkappa htheta hphase).subset <| by
    rintro z hz
    exact ⟨thetaHalfOpenFundamentalDomain_subset hz.1, hz.2⟩

/-- Half-open zero representatives map onto the full projective zero-orbit divisor. -/
theorem thetaGlobalInteriorZeroOrbits_eq_halfOpen_image
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hepsilon : epsilon ≠ 0) :
    thetaGlobalInteriorZeroOrbits f =
      thetaInteriorOrbit '' thetaHalfOpenInteriorZeros f := by
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨w, hw, horbit⟩ :=
      exists_thetaInteriorOrbit_eq_of_mem_thetaHalfOpenFundamentalDomain z
    have hrel : MulAction.orbitRel thetaProjectiveGroup UpperHalfPlane w z :=
      Quotient.exact horbit
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hrel
    have gmem := g.property
    change (g : Equiv.Perm UpperHalfPlane) ∈ ThetaGroup.map thetaActionHom at gmem
    rw [Subgroup.mem_map] at gmem
    obtain ⟨gamma, hgamma, hmap⟩ := gmem
    have hgammaPoint : gamma • z = w := by
      rw [← hg]
      change gamma • z = (g : Equiv.Perm UpperHalfPlane) z
      rw [← hmap]
      rfl
    have hwzero : thetaRescaledFun f w = 0 := by
      have hz' := thetaRescaledFun_eq_zero_ThetaGroup
        f hf hepsilon gamma hgamma z hz
      simpa only [hgammaPoint] using hz'
    exact ⟨w, ⟨hw, hwzero⟩, horbit⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz.2, rfl⟩

/-- The half-open zero representatives are in bijection with the full projective zero divisor. -/
theorem thetaInteriorOrbit_bijOn_halfOpenZeros
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hepsilon : epsilon ≠ 0) :
    Set.BijOn thetaInteriorOrbit (thetaHalfOpenInteriorZeros f)
      (thetaGlobalInteriorZeroOrbits f) := by
  refine ⟨?_, thetaInteriorOrbit_injOn_thetaHalfOpenFundamentalDomain.mono
    (fun _ hz ↦ hz.1), ?_⟩
  · intro z hz
    exact ⟨z, hz.2, rfl⟩
  · intro q hq
    rw [thetaGlobalInteriorZeroOrbits_eq_halfOpen_image f hf hepsilon] at hq
    exact hq

private theorem Finset.sum_ite_eq_indicator_add_sum_erase
    {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (S : Finset α) (e : α) (a : M) (b : α → M) :
    (∑ q ∈ S, if q = e then a else b q) =
      (if e ∈ S then a else 0) + ∑ q ∈ S.erase e, b q := by
  classical
  by_cases he : e ∈ S
  · rw [ite_eq_left he, ← S.sum_erase_add (fun q ↦ if q = e then a else b q) he]
    have hsum : (∑ q ∈ S.erase e, if q = e then a else b q) =
        ∑ q ∈ S.erase e, b q := by
      apply Finset.sum_congr rfl
      intro q hq
      exact ite_eq_right (Finset.ne_of_mem_erase hq)
    rw [hsum, ite_eq_left rfl, add_comm]
  · rw [ite_eq_right he, Finset.erase_eq_self.mpr he, zero_add]
    apply Finset.sum_congr rfl
    intro q hq
    exact ite_eq_right (by
      intro hqe
      subst q
      exact he hq)

/-- The finite global interior divisor with the elliptic orbit given its orbifold half-weight. -/
def thetaGlobalInteriorOrbifoldMass
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hepsilon : epsilon ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) : ℝ :=
  by
    classical
    exact ∑ q ∈ (finite_thetaGlobalInteriorZeroOrbits
        f hf delta hkappa htheta hphase).toFinset,
      if q = thetaEllipticOrbit then thetaEllipticOrbifoldOrder f hf
      else (thetaInteriorOrbitOrder f hf hepsilon q : ℝ)

/-- Splitting off the distinguished elliptic orbit leaves precisely the other-orbit mass. -/
theorem thetaGlobalInteriorOrbifoldMass_eq
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hepsilon : epsilon ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    thetaGlobalInteriorOrbifoldMass
        f hf hepsilon delta hkappa htheta hphase =
      thetaEllipticOrbifoldOrder f hf +
        thetaOtherInteriorOrbitMass
          f hf hepsilon delta hkappa htheta hphase := by
  classical
  let Q : Finset ThetaInteriorOrbit :=
    (finite_thetaGlobalInteriorZeroOrbits
      f hf delta hkappa htheta hphase).toFinset
  have hsplit := Finset.sum_ite_eq_indicator_add_sum_erase Q thetaEllipticOrbit
    (thetaEllipticOrbifoldOrder f hf)
    (fun q ↦ (thetaInteriorOrbitOrder f hf hepsilon q : ℝ))
  have hother :
      ∑ q ∈ Q.erase thetaEllipticOrbit,
          (thetaInteriorOrbitOrder f hf hepsilon q : ℝ) =
        thetaOtherInteriorOrbitMass
          f hf hepsilon delta hkappa htheta hphase := by
    unfold thetaOtherInteriorOrbitMass
    apply Finset.sum_congr
    · ext q
      simp [Q, thetaOtherInteriorZeroOrbits, and_comm]
    · intro q _
      rfl
  rw [hother] at hsplit
  unfold thetaGlobalInteriorOrbifoldMass
  change (∑ q ∈ Q, if q = thetaEllipticOrbit then
      thetaEllipticOrbifoldOrder f hf
    else (thetaInteriorOrbitOrder f hf hepsilon q : ℝ)) = _
  rw [hsplit]
  by_cases hE : thetaEllipticOrbit ∈ Q
  · rw [ite_eq_left hE]
  · rw [ite_eq_right hE]
    have hInonzero : thetaRescaledFun f UpperHalfPlane.I ≠ 0 := by
      intro hzero
      apply hE
      simpa [Q] using
        (show thetaEllipticOrbit ∈ thetaGlobalInteriorZeroOrbits f from
          ⟨UpperHalfPlane.I, hzero, rfl⟩)
    have horder : thetaInteriorOrder f hf UpperHalfPlane.I = 0 :=
      (thetaInteriorOrder_eq_zero_iff f hf UpperHalfPlane.I).2 hInonzero
    unfold thetaEllipticOrbifoldOrder
    rw [horder]
    norm_num

/-! ## Elementary containment of the six-piece contour -/

private theorem thetaPaperCuspPoint_re_formula {B x : ℝ} (hB : 0 < B) :
    (thetaPaperCuspPoint B x).re = 1 - x / (x ^ 2 + B ^ 2) := by
  have hden : x ^ 2 + B ^ 2 ≠ 0 := by positivity
  rw [thetaPaperCuspPoint, Complex.sub_re, Complex.one_re, Complex.inv_re]
  simp [Complex.normSq_apply]
  field_simp [hden]

private theorem thetaPaperCuspPoint_im_formula {B x : ℝ} (hB : 0 < B) :
    (thetaPaperCuspPoint B x).im = B / (x ^ 2 + B ^ 2) := by
  have hden : x ^ 2 + B ^ 2 ≠ 0 := by positivity
  rw [thetaPaperCuspPoint, Complex.sub_im, Complex.one_im, Complex.inv_im]
  simp [Complex.normSq_apply]
  field_simp [hden]

private theorem thetaPaperCuspPoint_normSq_sub_one {B x : ℝ} (hB : 0 < B) :
    Complex.normSq (thetaPaperCuspPoint B x) - 1 =
      (1 - 2 * x) / (x ^ 2 + B ^ 2) := by
  have hden : x ^ 2 + B ^ 2 ≠ 0 := by positivity
  rw [Complex.normSq_apply, thetaPaperCuspPoint_re_formula hB,
    thetaPaperCuspPoint_im_formula hB]
  field_simp [hden]
  ring

private theorem thetaPaperCuspPoint_sub_two_normSq_sub_one {B x : ℝ} (hB : 0 < B) :
    Complex.normSq (thetaPaperCuspPoint B x - 2) - 1 =
      (1 + 2 * x) / (x ^ 2 + B ^ 2) := by
  have hden : x ^ 2 + B ^ 2 ≠ 0 := by positivity
  rw [Complex.normSq_apply]
  simp [thetaPaperCuspPoint_re_formula hB,
    thetaPaperCuspPoint_im_formula hB]
  field_simp [hden]
  ring

private theorem one_le_norm_thetaPaperCuspPoint {B x : ℝ} (hB : 0 < B)
    (hx : x ≤ 1 / 2) : 1 ≤ ‖thetaPaperCuspPoint B x‖ := by
  apply Complex.one_le_normSq_iff.mp
  have hden : 0 < x ^ 2 + B ^ 2 := by positivity
  have h := thetaPaperCuspPoint_normSq_sub_one (B := B) (x := x) hB
  have hfrac : 0 ≤ (1 - 2 * x) / (x ^ 2 + B ^ 2) := div_nonneg (by linarith) hden.le
  linarith

private theorem one_le_norm_thetaPaperCuspPoint_sub_two {B x : ℝ} (hB : 0 < B)
    (hx : -(1 / 2) ≤ x) : 1 ≤ ‖thetaPaperCuspPoint B x - 2‖ := by
  apply Complex.one_le_normSq_iff.mp
  have hden : 0 < x ^ 2 + B ^ 2 := by positivity
  have h := thetaPaperCuspPoint_sub_two_normSq_sub_one (B := B) (x := x) hB
  have hfrac : 0 ≤ (1 + 2 * x) / (x ^ 2 + B ^ 2) := div_nonneg (by linarith) hden.le
  linarith

/-- The completed theta contour stays on or outside the unit circle. -/
theorem one_le_norm_thetaBoundary {B H t : ℝ}
    (hB : 1 / 2 < B) (hH : 1 < H) (ht : t ∈ Icc (0 : ℝ) 6) :
    1 ≤ ‖thetaBoundary B H t‖ := by
  have hBpos : 0 < B := by linarith
  rcases le_or_gt t 1 with h1 | h1
  · rw [thetaBoundary_of_le_one h1]
    have hre : (thetaBoundarySegment1 B H t).re = 1 := by
      rw [thetaBoundarySegment1, AffineMap.lineMap_apply_module]
      simp only [Complex.add_re, Complex.real_smul, Complex.one_re, Complex.mul_re,
        Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero,
        zero_mul, add_zero]
      ring
    calc
      1 = |(thetaBoundarySegment1 B H t).re| := by rw [hre, abs_one]
      _ ≤ ‖thetaBoundarySegment1 B H t‖ := Complex.abs_re_le_norm _
  rcases le_or_gt t 2 with h2 | h2
  · rw [thetaBoundary_of_one_lt_of_le_two h1 h2]
    have him := thetaBoundarySegment2_im H t
    have hHpos : 0 < H := by linarith
    calc
      1 ≤ H := hH.le
      _ = |(thetaBoundarySegment2 H t).im| := by rw [him, abs_of_pos hHpos]
      _ ≤ ‖thetaBoundarySegment2 H t‖ := Complex.abs_im_le_norm _
  rcases le_or_gt t 3 with h3 | h3
  · rw [thetaBoundary_of_two_lt_of_le_three h2 h3]
    have hre : (thetaBoundarySegment3 B H t).re = -1 := by
      rw [thetaBoundarySegment3, AffineMap.lineMap_apply_module]
      simp only [Complex.add_re, Complex.real_smul, Complex.neg_re, Complex.one_re,
        Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, mul_zero, zero_mul, add_zero]
      ring
    calc
      1 = |(thetaBoundarySegment3 B H t).re| := by rw [hre, abs_neg, abs_one]
      _ ≤ ‖thetaBoundarySegment3 B H t‖ := Complex.abs_re_le_norm _
  rcases le_or_gt t 4 with h4 | h4
  · rw [thetaBoundary_of_three_lt_of_le_four h3 h4]
    rw [thetaBoundarySegment4]
    apply one_le_norm_thetaPaperCuspPoint_sub_two hBpos
    linarith
  rcases le_or_gt t 5 with h5 | h5
  · rw [thetaBoundary_of_four_lt_of_le_five h4 h5, thetaBoundarySegment5]
    rw [norm_circleMap_zero, abs_one]
  · rw [thetaBoundary_of_five_lt h5]
    change 1 ≤ ‖thetaPaperCuspPoint B ((6 - t) / 2)‖
    apply one_le_norm_thetaPaperCuspPoint hBpos
    linarith [ht.2]

private theorem thetaPaperCuspPoint_re_mem_Icc {B x : ℝ} (hB : 1 / 2 < B)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (thetaPaperCuspPoint B x).re ∈ Icc (0 : ℝ) 1 := by
  have hBpos : 0 < B := by linarith
  have hden : 0 < x ^ 2 + B ^ 2 := by positivity
  have hBsq : 1 / 4 < B ^ 2 := by nlinarith
  have hxden : x ≤ x ^ 2 + B ^ 2 := by
    nlinarith [sq_nonneg (x - 1 / 2)]
  rw [thetaPaperCuspPoint_re_formula hBpos]
  constructor
  · have := (div_le_one hden).2 hxden
    linarith
  · exact sub_le_self _ (div_nonneg hx0 hden.le)

private theorem thetaPaperCuspPoint_sub_two_re_mem_Icc {B x : ℝ}
    (hB : 1 / 2 < B) (hx0 : -(1 / 2) ≤ x) (hx1 : x ≤ 0) :
    (thetaPaperCuspPoint B x - 2).re ∈ Icc (-1 : ℝ) 0 := by
  have hBpos : 0 < B := by linarith
  have hden : 0 < x ^ 2 + B ^ 2 := by positivity
  have hBsq : 1 / 4 < B ^ 2 := by nlinarith
  have hxden : -x ≤ x ^ 2 + B ^ 2 := by
    nlinarith [sq_nonneg (x + 1 / 2)]
  have hre : (thetaPaperCuspPoint B x - 2).re =
      -1 - x / (x ^ 2 + B ^ 2) := by
    rw [Complex.sub_re, thetaPaperCuspPoint_re_formula hBpos]
    norm_num
    ring
  constructor
  · rw [hre]
    have hfrac : x / (x ^ 2 + B ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hx1 hden.le
    linarith
  · rw [hre]
    have := (div_le_one hden).2 hxden
    rw [neg_div] at this
    linarith

/-- The completed theta contour remains in the closed theta strip. -/
theorem abs_re_thetaBoundary_le_one {B H t : ℝ}
    (hB : 1 / 2 < B) (ht : t ∈ Icc (0 : ℝ) 6) :
    |(thetaBoundary B H t).re| ≤ 1 := by
  rcases le_or_gt t 1 with h1 | h1
  · rw [thetaBoundary_of_le_one h1]
    have hre : (thetaBoundarySegment1 B H t).re = 1 := by
      rw [thetaBoundarySegment1, AffineMap.lineMap_apply_module]
      simp only [Complex.add_re, Complex.real_smul, Complex.one_re, Complex.mul_re,
        Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero,
        zero_mul, add_zero]
      ring
    rw [hre, abs_one]
  rcases le_or_gt t 2 with h2 | h2
  · rw [thetaBoundary_of_one_lt_of_le_two h1 h2]
    have hre : (thetaBoundarySegment2 H t).re = 3 - 2 * t := by
      rw [thetaBoundarySegment2, AffineMap.lineMap_apply_module]
      simp only [Complex.add_re, Complex.real_smul, Complex.one_re, Complex.neg_re,
        Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, mul_zero, zero_mul, add_zero]
      ring
    rw [hre, abs_le]
    constructor <;> linarith
  rcases le_or_gt t 3 with h3 | h3
  · rw [thetaBoundary_of_two_lt_of_le_three h2 h3]
    have hre : (thetaBoundarySegment3 B H t).re = -1 := by
      rw [thetaBoundarySegment3, AffineMap.lineMap_apply_module]
      simp only [Complex.add_re, Complex.real_smul, Complex.neg_re, Complex.one_re,
        Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, mul_zero, zero_mul, add_zero]
      ring
    rw [hre, abs_neg, abs_one]
  rcases le_or_gt t 4 with h4 | h4
  · rw [thetaBoundary_of_three_lt_of_le_four h3 h4, thetaBoundarySegment4]
    have hrange := thetaPaperCuspPoint_sub_two_re_mem_Icc hB
      (x := (3 - t) / 2) (by linarith) (by linarith)
    exact (abs_le.mpr ⟨hrange.1, hrange.2.trans (by norm_num)⟩)
  rcases le_or_gt t 5 with h5 | h5
  · rw [thetaBoundary_of_four_lt_of_le_five h4 h5]
    have habs := Complex.abs_re_le_norm (thetaBoundarySegment5 B t)
    rw [thetaBoundarySegment5, norm_circleMap_zero, abs_one] at habs
    exact habs
  · rw [thetaBoundary_of_five_lt h5, thetaBoundarySegment6]
    have hrange := thetaPaperCuspPoint_re_mem_Icc hB
      (x := (6 - t) / 2) (by linarith [ht.2]) (by linarith)
    exact abs_le.mpr ⟨(by linarith [hrange.1]), hrange.2⟩

private theorem thetaPaperCuspPoint_im_le_inv {B x : ℝ} (hB : 0 < B) :
    (thetaPaperCuspPoint B x).im ≤ B⁻¹ := by
  have hden : 0 < x ^ 2 + B ^ 2 := by positivity
  rw [thetaPaperCuspPoint_im_formula hB, inv_eq_one_div]
  rw [div_le_div_iff₀ hden hB]
  nlinarith [sq_nonneg x]

/-- The ceiling bounds the imaginary coordinate of the completed theta contour. -/
theorem thetaBoundary_im_le {B H t : ℝ}
    (hB : 1 / 2 < B) (hBH : B⁻¹ ≤ H) (hH : 1 ≤ H)
    (ht : t ∈ Icc (0 : ℝ) 6) :
    (thetaBoundary B H t).im ≤ H := by
  have hBpos : 0 < B := by linarith
  rcases le_or_gt t 1 with h1 | h1
  · rw [thetaBoundary_of_le_one h1, thetaBoundarySegment1,
      AffineMap.lineMap_apply_module]
    simp only [Complex.add_im, Complex.real_smul, Complex.one_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_one,
      zero_mul, add_zero]
    have ht0 : 0 ≤ t := ht.1
    nlinarith
  rcases le_or_gt t 2 with h2 | h2
  · rw [thetaBoundary_of_one_lt_of_le_two h1 h2, thetaBoundarySegment2_im]
  rcases le_or_gt t 3 with h3 | h3
  · rw [thetaBoundary_of_two_lt_of_le_three h2 h3, thetaBoundarySegment3,
      AffineMap.lineMap_apply_module]
    simp only [Complex.add_im, Complex.real_smul, Complex.neg_im, Complex.one_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
      Complex.I_re, mul_one, zero_mul, add_zero]
    nlinarith
  rcases le_or_gt t 4 with h4 | h4
  · rw [thetaBoundary_of_three_lt_of_le_four h3 h4, thetaBoundarySegment4,
      Complex.sub_im]
    norm_num
    exact (thetaPaperCuspPoint_im_le_inv hBpos).trans hBH
  rcases le_or_gt t 5 with h5 | h5
  · rw [thetaBoundary_of_four_lt_of_le_five h4 h5, thetaBoundarySegment5]
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
    rw [Complex.exp_ofReal_mul_I_im]
    exact (Real.sin_le_one _).trans hH
  · rw [thetaBoundary_of_five_lt h5, thetaBoundarySegment6]
    exact (thetaPaperCuspPoint_im_le_inv hBpos).trans hBH

/-! ## Exterior winding weights -/

/-- Winding transport through any explicitly unbounded connected region disjoint from the
completed theta contour. -/
theorem windingNumber_thetaBoundary_eq_zero_of_mem_preconnected {B H : ℝ}
    (hB : 1 / 2 < B) (hBH : B⁻¹ < H) {S : Set ℂ}
    (hconn : IsPreconnected S)
    (hdisj : S ⊆ (thetaBoundary B H '' uIcc (0 : ℝ) 6)ᶜ)
    (hunb : ∀ R : ℝ, ∃ z ∈ S, R < ‖z‖) {w : ℂ} (hw : w ∈ S) :
    windingNumber (thetaBoundary B H) 0 6 w = 0 := by
  refine (isPwC1ImmersionOn_thetaBoundary hB hBH).isPiecewiseC1On
    |>.windingNumber_eq_zero_of_unbounded_component thetaBoundary_closed fun hbdd => ?_
  obtain ⟨r, hr⟩ := hbdd.subset_closedBall 0
  obtain ⟨z, hzS, hzr⟩ := hunb r
  have hzcomp : z ∈ connectedComponentIn
      ((thetaBoundary B H '' uIcc (0 : ℝ) 6)ᶜ) w :=
    hconn.subset_connectedComponentIn hw hdisj hzS
  have := hr hzcomp
  rw [Metric.mem_closedBall, dist_zero_right] at this
  linarith

/-- Every point below the real axis has winding weight zero. -/
@[simp]
theorem windingNumber_thetaBoundary_eq_zero_of_im_neg {B H : ℝ}
    (hB : 1 / 2 < B) (hBH : B⁻¹ < H) {w : ℂ} (hw : w.im < 0) :
    windingNumber (thetaBoundary B H) 0 6 w = 0 := by
  refine windingNumber_thetaBoundary_eq_zero_of_mem_preconnected hB hBH
    (convex_halfSpace_im_lt _).isPreconnected ?_
      (fun R ↦ ⟨((-(max R 0 + 1) : ℝ) : ℂ) * I, ?_, ?_⟩) hw
  · rintro z hz ⟨t, ht, rfl⟩
    exact absurd hz (not_lt.mpr (thetaBoundary_im_pos hB hBH ht).le)
  · rw [Set.mem_ofPred_eq, Complex.mul_I_im, Complex.ofReal_re]
    nlinarith [le_max_right R 0]
  · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonpos (by nlinarith [le_max_right R 0])]
    nlinarith [le_max_left R 0]

/-- Every point strictly right of the theta strip has winding weight zero. -/
@[simp]
theorem windingNumber_thetaBoundary_eq_zero_of_one_lt_re {B H : ℝ}
    (hB : 1 / 2 < B) (hBH : B⁻¹ < H) {w : ℂ} (hw : 1 < w.re) :
    windingNumber (thetaBoundary B H) 0 6 w = 0 := by
  refine windingNumber_thetaBoundary_eq_zero_of_mem_preconnected hB hBH
    (convex_halfSpace_re_gt _).isPreconnected ?_
      (fun R ↦ ⟨((max R 0 + 2 : ℝ) : ℂ), ?_, ?_⟩) hw
  · rintro z hz ⟨t, ht, rfl⟩
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)] at ht
    have hre := (abs_le.mp (abs_re_thetaBoundary_le_one (H := H) hB ht)).2
    rw [Set.mem_ofPred_eq] at hz
    linarith
  · rw [Set.mem_ofPred_eq, Complex.ofReal_re]
    nlinarith [le_max_right R 0]
  · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [le_max_left R 0]

/-- Every point strictly left of the theta strip has winding weight zero. -/
@[simp]
theorem windingNumber_thetaBoundary_eq_zero_of_re_lt_neg_one {B H : ℝ}
    (hB : 1 / 2 < B) (hBH : B⁻¹ < H) {w : ℂ} (hw : w.re < -1) :
    windingNumber (thetaBoundary B H) 0 6 w = 0 := by
  refine windingNumber_thetaBoundary_eq_zero_of_mem_preconnected hB hBH
    (convex_halfSpace_re_lt _).isPreconnected ?_
      (fun R ↦ ⟨((-(max R 0 + 2) : ℝ) : ℂ), ?_, ?_⟩) hw
  · rintro z hz ⟨t, ht, rfl⟩
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)] at ht
    have hre := (abs_le.mp (abs_re_thetaBoundary_le_one (H := H) hB ht)).1
    rw [Set.mem_ofPred_eq] at hz
    linarith
  · rw [Set.mem_ofPred_eq, Complex.ofReal_re]
    nlinarith [le_max_right R 0]
  · rw [Complex.norm_real,
      Real.norm_of_nonpos (by nlinarith [le_max_right R 0])]
    nlinarith [le_max_left R 0]

/-- Every point strictly above the ceiling has winding weight zero. -/
@[simp]
theorem windingNumber_thetaBoundary_eq_zero_of_lt_im {B H : ℝ}
    (hB : 1 / 2 < B) (hBH : B⁻¹ < H) (hH : 1 ≤ H)
    {w : ℂ} (hw : H < w.im) :
    windingNumber (thetaBoundary B H) 0 6 w = 0 := by
  refine windingNumber_thetaBoundary_eq_zero_of_mem_preconnected hB hBH
    (convex_halfSpace_im_gt _).isPreconnected ?_
      (fun R ↦ ⟨((H + max R 0 + 1 : ℝ) : ℂ) * I, ?_, ?_⟩) hw
  · rintro z hz ⟨t, ht, rfl⟩
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)] at ht
    have him := thetaBoundary_im_le hB hBH.le hH ht
    rw [Set.mem_ofPred_eq] at hz
    linarith
  · rw [Set.mem_ofPred_eq]
    simp only [Complex.mul_I_im, Complex.ofReal_re]
    nlinarith [le_max_right R 0]
  · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by nlinarith [le_max_right R 0])]
    nlinarith [le_max_left R 0]

/-- Every point in the open unit disc has winding weight zero. -/
@[simp]
theorem windingNumber_thetaBoundary_eq_zero_of_norm_lt_one {B H : ℝ}
    (hB : 1 / 2 < B) (hBH : B⁻¹ < H) (hH : 1 < H)
    {w : ℂ} (hw : ‖w‖ < 1) :
    windingNumber (thetaBoundary B H) 0 6 w = 0 := by
  let q : ℂ := -(1 / 2 : ℂ) * I
  have hqball : q ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_I, mul_one]
    norm_num
  have hqbelow : q ∈ {z : ℂ | z.im < 0} := by
    dsimp [q]
    norm_num
  have hconn : IsPreconnected
      (Metric.ball (0 : ℂ) 1 ∪ {z : ℂ | z.im < 0}) :=
    IsPreconnected.union q hqball hqbelow
      (convex_ball 0 1).isPreconnected (convex_halfSpace_im_lt _).isPreconnected
  refine windingNumber_thetaBoundary_eq_zero_of_mem_preconnected hB hBH hconn ?_
    (fun R ↦ ⟨((-(max R 0 + 1) : ℝ) : ℂ) * I, Or.inr ?_, ?_⟩)
    (Or.inl (by rwa [Metric.mem_ball, dist_zero_right]))
  · rintro z (hz | hz) ⟨t, ht, rfl⟩
    · rw [Metric.mem_ball, dist_zero_right] at hz
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)] at ht
      exact absurd hz (not_lt.mpr (one_le_norm_thetaBoundary hB hH ht))
    · exact absurd hz (not_lt.mpr (thetaBoundary_im_pos hB hBH ht).le)
  · rw [Set.mem_ofPred_eq, Complex.mul_I_im, Complex.ofReal_re]
    nlinarith [le_max_right R 0]
  · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonpos (by nlinarith [le_max_right R 0])]
    nlinarith [le_max_left R 0]

/-! ## The ideal comparison contour -/

private def thetaIdealBoundarySegment1 (H t : ℝ) : ℂ :=
  AffineMap.lineMap 1 (1 + H * I) t

private def thetaIdealBoundarySegment2 (H t : ℝ) : ℂ :=
  AffineMap.lineMap (1 + H * I) (-1 + H * I) (t - 1)

private def thetaIdealBoundarySegment3 (H t : ℝ) : ℂ :=
  AffineMap.lineMap (-1 + H * I) (-1) (t - 2)

private def thetaIdealBoundarySegment4 (_t : ℝ) : ℂ := -1

private def thetaIdealBoundarySegment5 (t : ℝ) : ℂ :=
  circleMap 0 1 ((5 - t) * Real.pi)

private def thetaIdealBoundarySegment6 (_t : ℝ) : ℂ := 1

/-- The limiting theta contour: the three outer rectangle sides, a pause at `-1`, the clockwise
upper semicircle, and a pause at `1`.  The pauses align it with the six genuine contour pieces. -/
private def thetaIdealBoundary (H : ℝ) : ℝ → ℂ := fun t =>
  if t ≤ 1 then thetaIdealBoundarySegment1 H t
  else if t ≤ 2 then thetaIdealBoundarySegment2 H t
  else if t ≤ 3 then thetaIdealBoundarySegment3 H t
  else if t ≤ 4 then thetaIdealBoundarySegment4 t
  else if t ≤ 5 then thetaIdealBoundarySegment5 t
  else thetaIdealBoundarySegment6 t

private theorem thetaIdealBoundary_of_le_one {H t : ℝ} (ht : t ≤ 1) :
    thetaIdealBoundary H t = thetaIdealBoundarySegment1 H t := by
  simp [thetaIdealBoundary, ht]

private theorem thetaIdealBoundary_of_one_lt_of_le_two {H t : ℝ}
    (h1 : 1 < t) (h2 : t ≤ 2) :
    thetaIdealBoundary H t = thetaIdealBoundarySegment2 H t := by
  simp [thetaIdealBoundary, not_le.mpr h1, h2]

private theorem thetaIdealBoundary_of_two_lt_of_le_three {H t : ℝ}
    (h2 : 2 < t) (h3 : t ≤ 3) :
    thetaIdealBoundary H t = thetaIdealBoundarySegment3 H t := by
  simp [thetaIdealBoundary, not_le.mpr h2, h3,
    not_le.mpr (by linarith : (1 : ℝ) < t)]

private theorem thetaIdealBoundary_of_three_lt_of_le_four {H t : ℝ}
    (h3 : 3 < t) (h4 : t ≤ 4) :
    thetaIdealBoundary H t = thetaIdealBoundarySegment4 t := by
  simp [thetaIdealBoundary, not_le.mpr h3, h4,
    not_le.mpr (by linarith : (1 : ℝ) < t),
    not_le.mpr (by linarith : (2 : ℝ) < t)]

private theorem thetaIdealBoundary_of_four_lt_of_le_five {H t : ℝ}
    (h4 : 4 < t) (h5 : t ≤ 5) :
    thetaIdealBoundary H t = thetaIdealBoundarySegment5 t := by
  simp [thetaIdealBoundary, not_le.mpr h4, h5,
    not_le.mpr (by linarith : (1 : ℝ) < t),
    not_le.mpr (by linarith : (2 : ℝ) < t),
    not_le.mpr (by linarith : (3 : ℝ) < t)]

private theorem thetaIdealBoundary_of_five_lt {H t : ℝ} (h5 : 5 < t) :
    thetaIdealBoundary H t = thetaIdealBoundarySegment6 t := by
  simp [thetaIdealBoundary, not_le.mpr h5,
    not_le.mpr (by linarith : (1 : ℝ) < t),
    not_le.mpr (by linarith : (2 : ℝ) < t),
    not_le.mpr (by linarith : (3 : ℝ) < t),
    not_le.mpr (by linarith : (4 : ℝ) < t)]

private theorem continuous_thetaIdealBoundary (H : ℝ) :
    Continuous (thetaIdealBoundary H) := by
  have h1 : Continuous (thetaIdealBoundarySegment1 H) := by
    unfold thetaIdealBoundarySegment1
    fun_prop
  have h2 : Continuous (thetaIdealBoundarySegment2 H) := by
    unfold thetaIdealBoundarySegment2
    fun_prop
  have h3 : Continuous (thetaIdealBoundarySegment3 H) := by
    unfold thetaIdealBoundarySegment3
    fun_prop
  have h4 : Continuous thetaIdealBoundarySegment4 := continuous_const
  have h5 : Continuous thetaIdealBoundarySegment5 := by
    unfold thetaIdealBoundarySegment5
    fun_prop
  have h6 : Continuous thetaIdealBoundarySegment6 := continuous_const
  unfold thetaIdealBoundary
  refine Continuous.if_le h1
    (Continuous.if_le h2
      (Continuous.if_le h3
        (Continuous.if_le h4 (Continuous.if_le h5 h6 continuous_id continuous_const
          fun t ht => ?_) continuous_id continuous_const fun t ht => ?_)
        continuous_id continuous_const fun t ht => ?_)
      continuous_id continuous_const fun t ht => ?_)
    continuous_id continuous_const fun t ht => ?_
  · subst t
    simp [thetaIdealBoundarySegment5, thetaIdealBoundarySegment6, circleMap]
  · subst t
    norm_num [thetaIdealBoundarySegment4, thetaIdealBoundarySegment5, circleMap]
  · subst t
    norm_num [thetaIdealBoundarySegment3, thetaIdealBoundarySegment4,
      AffineMap.lineMap_apply]
  · subst t
    norm_num [thetaIdealBoundarySegment2, thetaIdealBoundarySegment3,
      AffineMap.lineMap_apply]
    ring
  · subst t
    norm_num [thetaIdealBoundarySegment1, thetaIdealBoundarySegment2,
      AffineMap.lineMap_apply]
    ring

@[simp]
private theorem thetaIdealBoundary_zero (H : ℝ) : thetaIdealBoundary H 0 = 1 := by
  rw [thetaIdealBoundary_of_le_one (by norm_num)]
  simp [thetaIdealBoundarySegment1, AffineMap.lineMap_apply]

@[simp]
private theorem thetaIdealBoundary_six (H : ℝ) : thetaIdealBoundary H 6 = 1 := by
  rw [thetaIdealBoundary_of_five_lt (by norm_num)]
  rfl

private theorem thetaIdealBoundary_closed (H : ℝ) :
    thetaIdealBoundary H 0 = thetaIdealBoundary H 6 := by simp

private theorem eqOn_thetaIdealBoundarySegment1 (H : ℝ) :
    EqOn (thetaIdealBoundary H) (thetaIdealBoundarySegment1 H) (Icc 0 1) := by
  intro t ht
  exact thetaIdealBoundary_of_le_one ht.2

private theorem eqOn_thetaIdealBoundarySegment2 (H : ℝ) :
    EqOn (thetaIdealBoundary H) (thetaIdealBoundarySegment2 H) (Icc 1 2) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | h1
  · rw [thetaIdealBoundary_of_le_one (by norm_num)]
    norm_num [thetaIdealBoundarySegment1, thetaIdealBoundarySegment2,
      AffineMap.lineMap_apply]
    ring
  · exact thetaIdealBoundary_of_one_lt_of_le_two h1 ht.2

private theorem eqOn_thetaIdealBoundarySegment3 (H : ℝ) :
    EqOn (thetaIdealBoundary H) (thetaIdealBoundarySegment3 H) (Icc 2 3) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | h2
  · rw [thetaIdealBoundary_of_one_lt_of_le_two (by norm_num) (by norm_num)]
    norm_num [thetaIdealBoundarySegment2, thetaIdealBoundarySegment3,
      AffineMap.lineMap_apply]
    ring
  · exact thetaIdealBoundary_of_two_lt_of_le_three h2 ht.2

private theorem eqOn_thetaIdealBoundarySegment4 (H : ℝ) :
    EqOn (thetaIdealBoundary H) thetaIdealBoundarySegment4 (Icc 3 4) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | h3
  · rw [thetaIdealBoundary_of_two_lt_of_le_three (by norm_num) (by norm_num)]
    norm_num [thetaIdealBoundarySegment3, thetaIdealBoundarySegment4,
      AffineMap.lineMap_apply]
  · exact thetaIdealBoundary_of_three_lt_of_le_four h3 ht.2

private theorem eqOn_thetaIdealBoundarySegment5 (H : ℝ) :
    EqOn (thetaIdealBoundary H) thetaIdealBoundarySegment5 (Icc 4 5) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | h4
  · rw [thetaIdealBoundary_of_three_lt_of_le_four (by norm_num) (by norm_num)]
    norm_num [thetaIdealBoundarySegment4, thetaIdealBoundarySegment5, circleMap]
  · exact thetaIdealBoundary_of_four_lt_of_le_five h4 ht.2

private theorem eqOn_thetaIdealBoundarySegment6 (H : ℝ) :
    EqOn (thetaIdealBoundary H) thetaIdealBoundarySegment6 (Icc 5 6) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | h5
  · rw [thetaIdealBoundary_of_four_lt_of_le_five (by norm_num) (by norm_num)]
    simp [thetaIdealBoundarySegment5, thetaIdealBoundarySegment6, circleMap]
  · exact thetaIdealBoundary_of_five_lt h5

private theorem isPiecewiseC1On_thetaIdealBoundary (H : ℝ) :
    IsPiecewiseC1On (thetaIdealBoundary H) 0 6 := by
  refine IsPiecewiseC1On.of_breakpoints
    (continuous_thetaIdealBoundary H).continuousOn thetaBoundaryCorners ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, mem_thetaBoundaryCorners] at hx
    rw [min_eq_left (by norm_num : (0 : ℝ) ≤ 6),
      max_eq_right (by norm_num : (0 : ℝ) ≤ 6)]
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
  · intro c d hsub hdis
    have hsub' : Icc c d ⊆ Icc (0 : ℝ) 6 := by
      rwa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)] at hsub
    rcases subset_thetaBoundary_piece_of_disjoint_corners hsub' hdis with
      h | h | h | h | h | h
    · exact (by unfold thetaIdealBoundarySegment1; fun_prop :
          ContDiff ℝ 1 (thetaIdealBoundarySegment1 H)).contDiffOn.congr
        (eqOn_thetaIdealBoundarySegment1 H) |>.mono h
    · exact (by unfold thetaIdealBoundarySegment2; fun_prop :
          ContDiff ℝ 1 (thetaIdealBoundarySegment2 H)).contDiffOn.congr
        (eqOn_thetaIdealBoundarySegment2 H) |>.mono h
    · exact (by unfold thetaIdealBoundarySegment3; fun_prop :
          ContDiff ℝ 1 (thetaIdealBoundarySegment3 H)).contDiffOn.congr
        (eqOn_thetaIdealBoundarySegment3 H) |>.mono h
    · exact (contDiff_const : ContDiff ℝ 1 thetaIdealBoundarySegment4).contDiffOn.congr
        (eqOn_thetaIdealBoundarySegment4 H) |>.mono h
    · exact (by
          unfold thetaIdealBoundarySegment5
          exact (contDiff_circleMap 0 1).comp (by fun_prop) :
          ContDiff ℝ 1 thetaIdealBoundarySegment5).contDiffOn.congr
        (eqOn_thetaIdealBoundarySegment5 H) |>.mono h
    · exact (contDiff_const : ContDiff ℝ 1 thetaIdealBoundarySegment6).contDiffOn.congr
        (eqOn_thetaIdealBoundarySegment6 H) |>.mono h

private theorem windingNumber_thetaBoundary_eq_ideal {B H : ℝ}
    (hB : 1 / 2 < B) (hBH : B⁻¹ < H) {w : ℂ}
    (hwLeft : -1 < w.re) (hwRight : w.re < 1)
    (hwNorm : 1 < ‖w‖) (hwBottom : B⁻¹ < w.im) (hwTop : w.im < H) :
    windingNumber (thetaBoundary B H) 0 6 w =
      windingNumber (thetaIdealBoundary H) 0 6 w := by
  have hBpos : 0 < B := by linarith
  symm
  refine (isPwC1ImmersionOn_thetaBoundary hB hBH).isPiecewiseC1On
    |>.windingNumber_eq_of_notMem_segment (isPiecewiseC1On_thetaIdealBoundary H)
      thetaBoundary_closed (thetaIdealBoundary_closed H) ?_
  intro t ht hwseg
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)] at ht
  rcases le_or_gt t 1 with h1 | h1
  · rw [thetaBoundary_of_le_one h1, thetaIdealBoundary_of_le_one h1, segment] at hwseg
    obtain ⟨a, b, ha, hb, hab, hw⟩ := hwseg
    have hre := congrArg Complex.re hw
    simp only [thetaBoundarySegment1, thetaIdealBoundarySegment1,
      AffineMap.lineMap_apply_module, Complex.add_re, Complex.real_smul,
      Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, add_zero] at hre
    have : w.re = 1 := by nlinarith
    linarith
  rcases le_or_gt t 2 with h2 | h2
  · rw [thetaBoundary_of_one_lt_of_le_two h1 h2,
      thetaIdealBoundary_of_one_lt_of_le_two h1 h2, segment] at hwseg
    obtain ⟨a, b, ha, hb, hab, hw⟩ := hwseg
    have him := congrArg Complex.im hw
    simp only [thetaBoundarySegment2, thetaIdealBoundarySegment2,
      AffineMap.lineMap_apply_module, Complex.add_im, Complex.real_smul,
      Complex.one_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im, Complex.I_re, zero_mul, mul_one,
      zero_add, add_zero] at him
    ring_nf at him
    have : w.im = (a + b) * H := by rw [← him]; ring
    rw [hab, one_mul] at this
    linarith
  rcases le_or_gt t 3 with h3 | h3
  · rw [thetaBoundary_of_two_lt_of_le_three h2 h3,
      thetaIdealBoundary_of_two_lt_of_le_three h2 h3, segment] at hwseg
    obtain ⟨a, b, ha, hb, hab, hw⟩ := hwseg
    have hre := congrArg Complex.re hw
    simp only [thetaBoundarySegment3, thetaIdealBoundarySegment3,
      AffineMap.lineMap_apply_module, Complex.add_re, Complex.real_smul,
      Complex.neg_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul,
      add_zero] at hre
    have : w.re = -1 := by nlinarith
    linarith
  rcases le_or_gt t 4 with h4 | h4
  · rw [thetaBoundary_of_three_lt_of_le_four h3 h4,
      thetaIdealBoundary_of_three_lt_of_le_four h3 h4, segment] at hwseg
    obtain ⟨a, b, ha, hb, hab, hw⟩ := hwseg
    have him := congrArg Complex.im hw
    have him0 : (thetaBoundarySegment4 B t).im ≤ B⁻¹ := by
      simpa [thetaBoundarySegment4] using
        (thetaPaperCuspPoint_im_le_inv (B := B) (x := (3 - t) / 2) hBpos)
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, thetaIdealBoundarySegment4,
      Complex.neg_im, Complex.one_im, mul_zero, zero_mul, add_zero] at him
    have : w.im ≤ B⁻¹ := by
      have hBinv : 0 < B⁻¹ := inv_pos.mpr hBpos
      nlinarith
    linarith
  rcases le_or_gt t 5 with h5 | h5
  · rw [thetaBoundary_of_four_lt_of_le_five h4 h5,
      thetaIdealBoundary_of_four_lt_of_le_five h4 h5, segment] at hwseg
    obtain ⟨a, b, ha, hb, hab, hw⟩ := hwseg
    have hnorm0 : ‖thetaBoundarySegment5 B t‖ = 1 := by
      rw [thetaBoundarySegment5, norm_circleMap_zero, abs_one]
    have hnorm1 : ‖thetaIdealBoundarySegment5 t‖ = 1 := by
      rw [thetaIdealBoundarySegment5, norm_circleMap_zero, abs_one]
    have htri : ‖w‖ ≤ 1 := by
      rw [← hw]
      calc
        ‖a • thetaBoundarySegment5 B t + b • thetaIdealBoundarySegment5 t‖ ≤
            ‖a • thetaBoundarySegment5 B t‖ + ‖b • thetaIdealBoundarySegment5 t‖ :=
          norm_add_le _ _
        _ = a + b := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
            hnorm0, hnorm1]
          ring
        _ = 1 := hab
    linarith
  · rw [thetaBoundary_of_five_lt h5, thetaIdealBoundary_of_five_lt h5, segment] at hwseg
    obtain ⟨a, b, ha, hb, hab, hw⟩ := hwseg
    have him := congrArg Complex.im hw
    have him0 : (thetaBoundarySegment6 B t).im ≤ B⁻¹ := by
      simpa [thetaBoundarySegment6] using
        (thetaPaperCuspPoint_im_le_inv (B := B) (x := (6 - t) / 2) hBpos)
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, thetaIdealBoundarySegment6,
      Complex.one_im, mul_zero, zero_mul, add_zero] at him
    have : w.im ≤ B⁻¹ := by
      have hBinv : 0 < B⁻¹ := inv_pos.mpr hBpos
      nlinarith
    linarith

@[simp]
private theorem thetaIdealBoundary_one (H : ℝ) :
    thetaIdealBoundary H 1 = 1 + H * I := by
  rw [thetaIdealBoundary_of_le_one (by norm_num)]
  simp [thetaIdealBoundarySegment1, AffineMap.lineMap_apply]
  ring

@[simp]
private theorem thetaIdealBoundary_two (H : ℝ) :
    thetaIdealBoundary H 2 = -1 + H * I := by
  rw [thetaIdealBoundary_of_one_lt_of_le_two (by norm_num) (by norm_num)]
  norm_num [thetaIdealBoundarySegment2, AffineMap.lineMap_apply]
  ring

@[simp]
private theorem thetaIdealBoundary_three (H : ℝ) :
    thetaIdealBoundary H 3 = -1 := by
  rw [thetaIdealBoundary_of_two_lt_of_le_three (by norm_num) (by norm_num)]
  norm_num [thetaIdealBoundarySegment3, AffineMap.lineMap_apply]

private theorem thetaIdealBoundary_ne_of_strict {H : ℝ} {w : ℂ}
    (hwLeft : -1 < w.re) (hwRight : w.re < 1) (hwNorm : 1 < ‖w‖)
    (hwPos : 0 < w.im) (hwTop : w.im < H) :
    ∀ t ∈ Icc (0 : ℝ) 6, thetaIdealBoundary H t ≠ w := by
  intro t ht heq
  rcases le_or_gt t 1 with h1 | h1
  · rw [thetaIdealBoundary_of_le_one h1] at heq
    have hre := congrArg Complex.re heq
    simp only [thetaIdealBoundarySegment1, AffineMap.lineMap_apply_module,
      Complex.add_re, Complex.real_smul, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
      mul_zero, zero_mul, add_zero] at hre
    linarith
  rcases le_or_gt t 2 with h2 | h2
  · rw [thetaIdealBoundary_of_one_lt_of_le_two h1 h2] at heq
    have him := congrArg Complex.im heq
    simp only [thetaIdealBoundarySegment2, AffineMap.lineMap_apply_module,
      Complex.add_im, Complex.real_smul, Complex.one_im, Complex.neg_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
      Complex.I_re, zero_mul, mul_one, zero_add, add_zero] at him
    ring_nf at him
    linarith
  rcases le_or_gt t 3 with h3 | h3
  · rw [thetaIdealBoundary_of_two_lt_of_le_three h2 h3] at heq
    have hre := congrArg Complex.re heq
    simp only [thetaIdealBoundarySegment3, AffineMap.lineMap_apply_module,
      Complex.add_re, Complex.real_smul, Complex.neg_re, Complex.one_re,
      Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, zero_mul, add_zero] at hre
    linarith
  rcases le_or_gt t 4 with h4 | h4
  · rw [thetaIdealBoundary_of_three_lt_of_le_four h3 h4,
      thetaIdealBoundarySegment4] at heq
    have hnorm := congrArg norm heq
    norm_num at hnorm
    linarith
  rcases le_or_gt t 5 with h5 | h5
  · rw [thetaIdealBoundary_of_four_lt_of_le_five h4 h5] at heq
    have hnorm := congrArg norm heq
    rw [thetaIdealBoundarySegment5, norm_circleMap_zero, abs_one] at hnorm
    linarith
  · rw [thetaIdealBoundary_of_five_lt h5, thetaIdealBoundarySegment6] at heq
    have hnorm := congrArg norm heq
    norm_num at hnorm
    linarith

private theorem thetaIdealBoundary_im_le_one_of_three_le {H t : ℝ}
    (ht : t ∈ Icc (3 : ℝ) 6) : (thetaIdealBoundary H t).im ≤ 1 := by
  rcases le_or_gt t 4 with h4 | h4
  · rcases eq_or_lt_of_le ht.1 with rfl | h3
    · simp
    · rw [thetaIdealBoundary_of_three_lt_of_le_four h3 h4,
        thetaIdealBoundarySegment4]
      norm_num
  rcases le_or_gt t 5 with h5 | h5
  · rw [thetaIdealBoundary_of_four_lt_of_le_five h4 h5]
    calc
      (thetaIdealBoundarySegment5 t).im ≤ ‖thetaIdealBoundarySegment5 t‖ :=
        Complex.im_le_norm _
      _ = 1 := by rw [thetaIdealBoundarySegment5, norm_circleMap_zero, abs_one]
  · rw [thetaIdealBoundary_of_five_lt h5, thetaIdealBoundarySegment6]
    norm_num

private theorem cauchyPVExistsAt_inv_sub_of_piecewiseC1_avoid
    {gamma : ℝ → ℂ} {a b : ℝ} {w : ℂ}
    (hgamma : IsPiecewiseC1On gamma a b)
    (havoid : ∀ t ∈ uIcc a b, gamma t ≠ w) :
    CauchyPVExistsAt gamma a b (fun z : ℂ ↦ (z - w)⁻¹) w := by
  exact cauchyPVExistsAt_of_avoidance hgamma.continuousOn havoid
    (intervalIntegrable_inv_sub_mul_deriv hgamma.continuousOn havoid
      hgamma.intervalIntegrable_deriv)

private theorem windingNumber_eq_log_of_slit
    {gamma : ℝ → ℂ} {a b : ℝ} {w : ℂ}
    (hgamma : IsPiecewiseC1On gamma a b)
    (havoid : ∀ t ∈ uIcc a b, gamma t ≠ w)
    (hslit : ∀ t ∈ uIcc a b,
      (gamma t - w) / (gamma a - w) ∈ Complex.slitPlane) :
    windingNumber gamma a b w =
      (2 * (Real.pi : ℂ) * I)⁻¹ * Complex.log ((gamma b - w) / (gamma a - w)) := by
  have hint := intervalIntegrable_inv_sub_mul_deriv hgamma.continuousOn havoid
    hgamma.intervalIntegrable_deriv
  obtain ⟨P, hP, hdiff⟩ := hgamma.exists_countable_differentiableAt
  rw [windingNumber_eq_integral_of_avoidance hgamma.continuousOn havoid hint,
    integral_inv_sub_mul_deriv_eq_log hP hgamma.continuousOn hdiff hslit hint]

private theorem windingNumber_thetaIdealBoundary_segment1_eq_log {H : ℝ} {w : ℂ}
    (hw : w.re < 1) :
    windingNumber (thetaIdealBoundary H) 0 1 w =
      (2 * (Real.pi : ℂ) * I)⁻¹ *
        Complex.log ((1 + H * I - w) / (1 - w)) := by
  have h01 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le (by norm_num)
  have hgamma := (isPiecewiseC1On_thetaIdealBoundary H).mono (by
    rw [h01, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)]
    exact Icc_subset_Icc le_rfl (by norm_num))
  have hre : ∀ t ∈ uIcc (0 : ℝ) 1,
      0 < (thetaIdealBoundary H t - w).re := by
    intro t ht
    rw [Complex.sub_re, eqOn_thetaIdealBoundarySegment1 H (h01 ▸ ht)]
    simp only [thetaIdealBoundarySegment1, AffineMap.lineMap_apply_module,
      Complex.add_re, Complex.real_smul, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
      mul_zero, zero_mul, add_zero]
    linarith
  simpa using windingNumber_eq_log_of_slit hgamma
    (fun t ht heq ↦ absurd (hre t ht) (by simp [heq]))
    (fun t ht ↦ TauCeti.div_mem_slitPlane_of_re_pos
      (hre 0 left_mem_uIcc) (hre t ht))

private theorem windingNumber_thetaIdealBoundary_segment2_eq_log {H : ℝ} {w : ℂ}
    (hw : w.im < H) :
    windingNumber (thetaIdealBoundary H) 1 2 w =
      (2 * (Real.pi : ℂ) * I)⁻¹ *
        Complex.log ((-1 + H * I - w) / (1 + H * I - w)) := by
  have h12 : uIcc (1 : ℝ) 2 = Icc 1 2 := uIcc_of_le (by norm_num)
  have hgamma := (isPiecewiseC1On_thetaIdealBoundary H).mono (by
    rw [h12, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)]
    exact Icc_subset_Icc (by norm_num) (by norm_num))
  have him : ∀ t ∈ uIcc (1 : ℝ) 2,
      0 < (thetaIdealBoundary H t - w).im := by
    intro t ht
    rw [Complex.sub_im, eqOn_thetaIdealBoundarySegment2 H (h12 ▸ ht)]
    simp only [thetaIdealBoundarySegment2, AffineMap.lineMap_apply_module,
      Complex.add_im, Complex.real_smul, Complex.one_im, Complex.neg_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
      Complex.I_re, zero_mul, mul_one, zero_add, add_zero]
    ring_nf
    linarith
  simpa using windingNumber_eq_log_of_slit hgamma
    (fun t ht heq ↦ absurd (him t ht) (by simp [heq]))
    (fun t ht ↦ TauCeti.div_mem_slitPlane_of_im_pos
      (him 1 left_mem_uIcc) (him t ht))

private theorem windingNumber_thetaIdealBoundary_segment3_eq_log {H : ℝ} {w : ℂ}
    (hw : -1 < w.re) :
    windingNumber (thetaIdealBoundary H) 2 3 w =
      (2 * (Real.pi : ℂ) * I)⁻¹ *
        Complex.log ((-1 - w) / (-1 + H * I - w)) := by
  have h23 : uIcc (2 : ℝ) 3 = Icc 2 3 := uIcc_of_le (by norm_num)
  have hgamma := (isPiecewiseC1On_thetaIdealBoundary H).mono (by
    rw [h23, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)]
    exact Icc_subset_Icc (by norm_num) (by norm_num))
  have hre : ∀ t ∈ uIcc (2 : ℝ) 3,
      (thetaIdealBoundary H t - w).re < 0 := by
    intro t ht
    rw [Complex.sub_re, eqOn_thetaIdealBoundarySegment3 H (h23 ▸ ht)]
    simp only [thetaIdealBoundarySegment3, AffineMap.lineMap_apply_module,
      Complex.add_re, Complex.real_smul, Complex.neg_re, Complex.one_re,
      Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, zero_mul, add_zero]
    linarith
  simpa using windingNumber_eq_log_of_slit hgamma
    (fun t ht heq ↦ absurd (hre t ht) (by simp [heq]))
    (fun t ht ↦ TauCeti.div_mem_slitPlane_of_re_neg
      (hre 2 left_mem_uIcc) (hre t ht))

private theorem windingNumber_thetaIdealBoundary_arc_eq_log {H : ℝ} {w : ℂ}
    (hw : 1 < w.im) :
    windingNumber (thetaIdealBoundary H) 3 6 w =
      (2 * (Real.pi : ℂ) * I)⁻¹ * Complex.log ((1 - w) / (-1 - w)) := by
  have h36 : uIcc (3 : ℝ) 6 = Icc 3 6 := uIcc_of_le (by norm_num)
  have hgamma := (isPiecewiseC1On_thetaIdealBoundary H).mono (by
    rw [h36, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)]
    exact Icc_subset_Icc (by norm_num) le_rfl)
  have him : ∀ t ∈ uIcc (3 : ℝ) 6,
      (thetaIdealBoundary H t - w).im < 0 := by
    intro t ht
    rw [Complex.sub_im]
    have hcurve := thetaIdealBoundary_im_le_one_of_three_le (H := H) (h36 ▸ ht)
    linarith
  simpa using windingNumber_eq_log_of_slit hgamma
    (fun t ht heq ↦ absurd (him t ht) (by simp [heq]))
    (fun t ht ↦ TauCeti.div_mem_slitPlane_of_im_neg
      (him 3 left_mem_uIcc) (him t ht))

private theorem arg_div_mem_Ioo_zero_pi {z1 z2 : ℂ}
    (hdet : 0 < z2.im * z1.re - z2.re * z1.im) :
    (z2 / z1).arg ∈ Ioo 0 Real.pi := by
  have hz1 : z1 ≠ 0 := by
    rintro rfl
    simp at hdet
  have him : 0 < (z2 / z1).im := by
    rw [Complex.div_im, div_sub_div_same]
    exact div_pos hdet (Complex.normSq_pos.mpr hz1)
  constructor
  · have hnonneg : 0 ≤ (z2 / z1).arg := Complex.arg_nonneg_iff.mpr him.le
    exact hnonneg.lt_of_ne fun hzero ↦ by
      have himzero := (Complex.arg_eq_zero_iff.mp hzero.symm).2
      exact him.ne' himzero
  · exact Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')

private theorem windingNumber_thetaIdealBoundary_eq_one_of_one_lt_im {H : ℝ} {w : ℂ}
    (hwLeft : -1 < w.re) (hwRight : w.re < 1)
    (hwOne : 1 < w.im) (hwTop : w.im < H) :
    windingNumber (thetaIdealBoundary H) 0 6 w = 1 := by
  have hwNorm : 1 < ‖w‖ := hwOne.trans_le (Complex.im_le_norm w)
  have hAvoidIcc := thetaIdealBoundary_ne_of_strict hwLeft hwRight hwNorm
    (by linarith) hwTop
  have hAvoid : ∀ t ∈ uIcc (0 : ℝ) 6, thetaIdealBoundary H t ≠ w := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)]
    exact hAvoidIcc
  have hsub {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 6) (hab : a ≤ b) :
      uIcc a b ⊆ uIcc (0 : ℝ) 6 := by
    rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)]
    exact Icc_subset_Icc ha hb
  have hgamma01 := (isPiecewiseC1On_thetaIdealBoundary H).mono
    (hsub (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) ≤ 1))
  have hgamma12 := (isPiecewiseC1On_thetaIdealBoundary H).mono
    (hsub (by norm_num) (by norm_num) (by norm_num : (1 : ℝ) ≤ 2))
  have hgamma23 := (isPiecewiseC1On_thetaIdealBoundary H).mono
    (hsub (by norm_num) (by norm_num) (by norm_num : (2 : ℝ) ≤ 3))
  have hgamma36 := (isPiecewiseC1On_thetaIdealBoundary H).mono
    (hsub (by norm_num) (by norm_num) (by norm_num : (3 : ℝ) ≤ 6))
  have hpv01 := cauchyPVExistsAt_inv_sub_of_piecewiseC1_avoid hgamma01
    (fun t ht ↦ hAvoid t (hsub (by norm_num) (by norm_num)
      (by norm_num : (0 : ℝ) ≤ 1) ht))
  have hpv12 := cauchyPVExistsAt_inv_sub_of_piecewiseC1_avoid hgamma12
    (fun t ht ↦ hAvoid t (hsub (by norm_num) (by norm_num)
      (by norm_num : (1 : ℝ) ≤ 2) ht))
  have hpv23 := cauchyPVExistsAt_inv_sub_of_piecewiseC1_avoid hgamma23
    (fun t ht ↦ hAvoid t (hsub (by norm_num) (by norm_num)
      (by norm_num : (2 : ℝ) ≤ 3) ht))
  have hpv36 := cauchyPVExistsAt_inv_sub_of_piecewiseC1_avoid hgamma36
    (fun t ht ↦ hAvoid t (hsub (by norm_num) (by norm_num)
      (by norm_num : (3 : ℝ) ≤ 6) ht))
  have hpv02 := hpv01.concat hpv12
  have hpv03 := hpv02.concat hpv23
  have hlog : windingNumber (thetaIdealBoundary H) 0 6 w =
      (2 * (Real.pi : ℂ) * I)⁻¹ *
        (Complex.log ((1 + H * I - w) / (1 - w)) +
          Complex.log ((-1 + H * I - w) / (1 + H * I - w)) +
          Complex.log ((-1 - w) / (-1 + H * I - w)) +
          Complex.log ((1 - w) / (-1 - w))) := by
    rw [windingNumber_concat hpv03 hpv36,
      windingNumber_concat hpv02 hpv23,
      windingNumber_concat hpv01 hpv12,
      windingNumber_thetaIdealBoundary_segment1_eq_log hwRight,
      windingNumber_thetaIdealBoundary_segment2_eq_log hwTop,
      windingNumber_thetaIdealBoundary_segment3_eq_log hwLeft,
      windingNumber_thetaIdealBoundary_arc_eq_log hwOne]
    ring
  obtain ⟨n, hn⟩ := (isPiecewiseC1On_thetaIdealBoundary H).exists_int_windingNumber
    (thetaIdealBoundary_closed H) hAvoid
  have hmul := (inv_mul_eq_iff_eq_mul₀ Complex.two_pi_I_ne_zero).mp
    (hlog.symm.trans hn)
  have hIm : 2 * Real.pi * (n : ℝ) =
      ((1 + H * I - w) / (1 - w)).arg +
        ((-1 + H * I - w) / (1 + H * I - w)).arg +
        ((-1 - w) / (-1 + H * I - w)).arg +
        ((1 - w) / (-1 - w)).arg := by
    simpa [Complex.log_im, Complex.add_im, Complex.mul_im] using
      congrArg Complex.im hmul.symm
  have ha1 := arg_div_mem_Ioo_zero_pi
    (z1 := 1 - w) (z2 := 1 + H * I - w) (by
      norm_num
      nlinarith [Real.pi_pos])
  have ha2 := arg_div_mem_Ioo_zero_pi
    (z1 := 1 + H * I - w) (z2 := -1 + H * I - w) (by
      norm_num
      nlinarith)
  have ha3 := arg_div_mem_Ioo_zero_pi
    (z1 := -1 + H * I - w) (z2 := -1 - w) (by
      norm_num
      nlinarith)
  have ha4 := arg_div_mem_Ioo_zero_pi
    (z1 := -1 - w) (z2 := 1 - w) (by
      norm_num
      nlinarith)
  have hcoef : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hn0R : (0 : ℝ) < (n : ℝ) := by
    by_contra hnot
    have hnle : (n : ℝ) ≤ 0 := le_of_not_gt hnot
    have hprodle : 2 * Real.pi * (n : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcoef.le hnle
    linarith [ha1.1, ha2.1, ha3.1, ha4.1]
  have hn2R : (n : ℝ) < 2 := by
    by_contra hnot
    have hnle : (2 : ℝ) ≤ (n : ℝ) := le_of_not_gt hnot
    have hprodle := mul_le_mul_of_nonneg_left hnle hcoef.le
    linarith [ha1.2, ha2.2, ha3.2, ha4.2]
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn0R
  have hn2 : n < (2 : ℤ) := by exact_mod_cast hn2R
  have hn1 : n = 1 := by omega
  simpa [hn1] using hn

private theorem windingNumber_thetaIdealBoundary_eq_one_of_strict {H : ℝ} {w : ℂ}
    (hH : 1 < H) (hwLeft : -1 < w.re) (hwRight : w.re < 1)
    (hwNorm : 1 < ‖w‖) (hwPos : 0 < w.im) (hwTop : w.im < H) :
    windingNumber (thetaIdealBoundary H) 0 6 w = 1 := by
  set y : ℝ := (max w.im 1 + H) / 2 with hyDef
  let wTop : ℂ := (w.re : ℂ) + (y : ℝ) * I
  have hyW : w.im ≤ y := by
    rw [hyDef]
    nlinarith [le_max_left w.im 1, hwTop]
  have hyOne : 1 < y := by
    rw [hyDef]
    nlinarith [le_max_right w.im 1]
  have hyTop : y < H := by
    rw [hyDef]
    rcases max_cases w.im 1 with ⟨heq, -⟩ | ⟨heq, -⟩ <;> rw [heq] <;> nlinarith
  have hwTopRe : wTop.re = w.re := by simp [wTop]
  have hwTopIm : wTop.im = y := by simp [wTop]
  have hsegmentFacts : ∀ z ∈ segment ℝ w wTop,
      -1 < z.re ∧ z.re < 1 ∧ 1 < ‖z‖ ∧ 0 < z.im ∧ z.im < H := by
    intro z hz
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have hre : (a • w + b • wTop).re = w.re := by
      rw [Complex.add_re, Complex.smul_re, Complex.smul_re, hwTopRe]
      linear_combination w.re * hab
    have him : (a • w + b • wTop).im = a * w.im + b * y := by
      rw [Complex.add_im, Complex.smul_im, Complex.smul_im, hwTopIm,
        smul_eq_mul, smul_eq_mul]
    have himLower : w.im ≤ a * w.im + b * y := by
      nlinarith [mul_nonneg hb (sub_nonneg.mpr hyW)]
    have himUpper : a * w.im + b * y < H := by
      have haw : a * w.im < a * H ∨ a = 0 := by
        rcases eq_or_lt_of_le ha with rfl | haPos
        · exact Or.inr rfl
        · exact Or.inl (mul_lt_mul_of_pos_left hwTop haPos)
      have hby : b * y < b * H ∨ b = 0 := by
        rcases eq_or_lt_of_le hb with rfl | hbPos
        · exact Or.inr rfl
        · exact Or.inl (mul_lt_mul_of_pos_left hyTop hbPos)
      rcases haw with haw | rfl <;> rcases hby with hby | rfl <;> nlinarith
    have hwSq : 1 < w.re * w.re + w.im * w.im := by
      have hsq := Complex.sq_norm w
      rw [Complex.normSq_apply] at hsq
      nlinarith [norm_nonneg w]
    have himSq : w.im * w.im ≤
        (a * w.im + b * y) * (a * w.im + b * y) :=
      mul_self_le_mul_self hwPos.le himLower
    have hnormSq : 1 < ‖a • w + b • wTop‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      nlinarith
    refine ⟨by rw [hre]; exact hwLeft, by rw [hre]; exact hwRight, ?_, ?_, ?_⟩
    · nlinarith [norm_nonneg (a • w + b • wTop)]
    · rw [him]
      exact hwPos.trans_le himLower
    · rw [him]
      exact himUpper
  have hsegmentAvoid : segment ℝ w wTop ⊆
      ((thetaIdealBoundary H '' uIcc (0 : ℝ) 6)ᶜ) := by
    intro z hz
    obtain ⟨hzLeft, hzRight, hzNorm, hzPos, hzTop⟩ := hsegmentFacts z hz
    rintro ⟨t, ht, htz⟩
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)] at ht
    exact thetaIdealBoundary_ne_of_strict hzLeft hzRight hzNorm hzPos hzTop t ht htz
  have hwTopComponent : wTop ∈ connectedComponentIn
      ((thetaIdealBoundary H '' uIcc (0 : ℝ) 6)ᶜ) w :=
    (convex_segment w wTop).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ w wTop) hsegmentAvoid (right_mem_segment ℝ w wTop)
  have htransport := (isPiecewiseC1On_thetaIdealBoundary H)
    |>.windingNumber_eq_of_mem_connectedComponentIn (thetaIdealBoundary_closed H) hwTopComponent
  exact htransport.symm.trans
    (windingNumber_thetaIdealBoundary_eq_one_of_one_lt_im
      (by simpa [wTop] using hwLeft) (by simpa [wTop] using hwRight)
      (by simpa [wTop] using hyOne) (by simpa [wTop] using hyTop))

/-- A point strictly inside the truncated theta polygon has winding weight `1`. -/
theorem windingNumber_thetaBoundary_eq_one_of_strictInterior {B H : ℝ}
    (hB : 1 / 2 < B) (hBH : B⁻¹ < H) (hH : 1 < H) {w : ℂ}
    (hwLeft : -1 < w.re) (hwRight : w.re < 1) (hwNorm : 1 < ‖w‖)
    (hwBottom : B⁻¹ < w.im) (hwTop : w.im < H) :
    windingNumber (thetaBoundary B H) 0 6 w = 1 := by
  rw [windingNumber_thetaBoundary_eq_ideal hB hBH hwLeft hwRight hwNorm hwBottom hwTop]
  exact windingNumber_thetaIdealBoundary_eq_one_of_strict hH hwLeft hwRight hwNorm
    ((inv_pos.mpr (by linarith : 0 < B)).trans hwBottom) hwTop

/-! ## Exact weights on the ordinary boundary

The next lemma is the logarithmic-telescope engine used at each smooth crossing.  It is kept
generic in the curve: the only theta-specific work below is choosing a branch cut which points
out of the truncated polygon and matching the spatial excision with a small parameter window.
-/

private theorem telescope_piece_of_slit_branch
    {gamma : ℝ → ℂ} {a b : ℝ} {w c : ℂ}
    (hgamma : IsPiecewiseC1On gamma a b) (hc : c ≠ 0) (hab : a ≤ b)
    (hslit : ∀ t ∈ Icc a b, (gamma t - w) * c ∈ Complex.slitPlane) :
    IntervalIntegrable
      (fun t ↦ deriv (fun s ↦ gamma s - w) t / (gamma t - w)) volume a b ∧
    ∫ t in a..b, deriv (fun s ↦ gamma s - w) t / (gamma t - w) =
      Complex.log ((gamma b - w) * c) - Complex.log ((gamma a - w) * c) := by
  have hne : ∀ t ∈ Icc a b, gamma t ≠ w := fun t ht heq ↦
    Complex.slitPlane_ne_zero (hslit t ht) (by rw [heq, sub_self, zero_mul])
  have hint : IntervalIntegrable
      (fun t ↦ (gamma t - w)⁻¹ * deriv gamma t) volume a b :=
    intervalIntegrable_inv_sub_mul_deriv hgamma.continuousOn
      (fun t ht ↦ hne t (by rwa [uIcc_of_le hab] at ht))
      hgamma.intervalIntegrable_deriv
  have hfun : (fun t ↦ deriv (fun s ↦ gamma s - w) t * c / ((gamma t - w) * c)) =
      fun t ↦ deriv (fun s ↦ gamma s - w) t / (gamma t - w) :=
    funext fun t ↦ mul_div_mul_right _ _ hc
  have hfun2 : (fun t ↦ deriv (fun s ↦ gamma s - w) t / (gamma t - w)) =
      fun t ↦ (gamma t - w)⁻¹ * deriv gamma t :=
    funext fun t ↦ by rw [deriv_sub_const, inv_mul_eq_div]
  obtain ⟨P, hP, hdiff⟩ := hgamma.exists_countable_differentiableAt
  have hdiff' : ∀ t ∈ Ioo (min a b) (max a b) \ P,
      HasDerivAt (fun s ↦ (gamma s - w) * c)
        (deriv (fun s ↦ gamma s - w) t * c) t := by
    intro t ht
    have hd := hdiff t ht
    simpa only [deriv_sub_const] using
      (hd.hasDerivAt.sub_const w).mul_const c
  have hmain := integral_deriv_div_eq_log_sub_log
    (f := fun s ↦ (gamma s - w) * c)
    (f' := fun t ↦ deriv (fun s ↦ gamma s - w) t * c)
    hP
    ((hgamma.continuousOn.sub continuousOn_const).mul continuousOn_const)
    hdiff' (fun t ht ↦ hslit t (by rwa [uIcc_of_le hab] at ht))
    (by rw [hfun, hfun2]; exact hint)
  rw [hfun] at hmain
  exact ⟨by rw [hfun2]; exact hint, hmain⟩

private theorem truncated_integral_spec_of_slit_branch
    {gamma : ℝ → ℂ} {A C t₀ delta epsilon : ℝ} {w c : ℂ}
    (hgamma : IsPiecewiseC1On gamma A C) (hclosed : gamma A = gamma C) (hc : c ≠ 0)
    (hA : A ≤ t₀ - delta) (hdelta : 0 < delta) (hC : t₀ + delta ≤ C)
    (hslit : ∀ t ∈ Icc A C, t ∉ Ioo (t₀ - delta) (t₀ + delta) →
      (gamma t - w) * c ∈ Complex.slitPlane)
    (hfar_left : ∀ s ∈ Ioo A (t₀ - delta), epsilon < ‖gamma s - w‖)
    (hfar_right : ∀ s ∈ Ioo (t₀ + delta) C, epsilon < ‖gamma s - w‖)
    (hnear : ∀ s ∈ Icc (t₀ - delta) (t₀ + delta),
      ‖gamma s - w‖ ≤ epsilon) :
    IntervalIntegrable (fun t ↦ if epsilon < ‖gamma t - w‖
        then (gamma t - w)⁻¹ * deriv gamma t else 0) volume A C ∧
    ∫ t in A..C, (if epsilon < ‖gamma t - w‖
        then (gamma t - w)⁻¹ * deriv gamma t else 0) =
      Complex.log ((gamma (t₀ - delta) - w) * c) -
        Complex.log ((gamma (t₀ + delta) - w) * c) := by
  have hAC : A ≤ C := hA.trans (by linarith)
  have hab2 : t₀ - delta ≤ t₀ + delta := by linarith
  obtain ⟨hiL, heL⟩ := telescope_piece_of_slit_branch
    (hgamma.mono (by
      rw [uIcc_of_le hA, uIcc_of_le hAC]
      exact Icc_subset_Icc le_rfl (by linarith))) hc hA
    (fun t ht ↦ hslit t ⟨ht.1, by linarith [ht.2]⟩
      (fun hmem ↦ absurd ht.2 (not_le.mpr hmem.1)))
  obtain ⟨hiR, heR⟩ := telescope_piece_of_slit_branch
    (hgamma.mono (by
      rw [uIcc_of_le hC, uIcc_of_le hAC]
      exact Icc_subset_Icc (by linarith) le_rfl)) hc hC
    (fun t ht ↦ hslit t ⟨by linarith [ht.1], ht.2⟩
      (fun hmem ↦ absurd ht.1 (not_le.mpr hmem.2)))
  have haeL := ae_logDeriv_sub_eq_truncated (γ := gamma) (z₀ := w) (ε := epsilon)
    hA hfar_left
  have haeR := ae_logDeriv_sub_eq_truncated (γ := gamma) (z₀ := w) (ε := epsilon)
    hC hfar_right
  obtain ⟨hiM, hM0⟩ :=
    intervalIntegrable_truncated_and_integral_truncated_eq_zero_of_norm_le
      (γ := gamma) (z₀ := w)
      (g := fun s ↦ (gamma s - w)⁻¹ * deriv gamma s)
      (Filter.Eventually.of_forall fun s hs ↦ hnear s
        (Ioc_subset_Icc_self (by rwa [uIoc_of_le hab2] at hs)))
  have hiL' := hiL.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr haeL)
  have hiR' := hiR.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr haeR)
  refine ⟨(hiL'.trans hiM).trans hiR', ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hiL'.trans hiM) hiR',
    ← intervalIntegral.integral_add_adjacent_intervals hiL' hiM, hM0, add_zero,
    ← intervalIntegral.integral_congr_ae haeL, ← intervalIntegral.integral_congr_ae haeR,
    heL, heR, hclosed]
  ring

private theorem thetaBoundary_sub_rightVertical {B H s : ℝ} {w : ℂ}
    (hre : w.re = 1) (hs : s ≤ 1) :
    thetaBoundary B H s - w =
      (((B⁻¹ + s * (H - B⁻¹) - w.im : ℝ) : ℂ) * I) := by
  rw [thetaBoundary_of_le_one hs, thetaBoundarySegment1,
    AffineMap.lineMap_apply_module]
  apply Complex.ext
  · simp [hre]
  · simp
    ring

private theorem thetaBoundary_ne_rightVertical {B H t : ℝ} {w : ℂ}
    (hB : 1 / 2 < B) (hre : w.re = 1) (hnorm : 1 < ‖w‖)
    (himBottom : B⁻¹ < w.im) (himTop : w.im < H)
    (ht : t ∈ Icc (0 : ℝ) 6)
    (htne : t ≠ (w.im - B⁻¹) / (H - B⁻¹)) :
    thetaBoundary B H t ≠ w := by
  have hBpos : 0 < B := by linarith
  have hk : 0 < H - B⁻¹ := by linarith
  intro heq
  rcases le_or_gt t 1 with h1 | h1
  · have hsub := thetaBoundary_sub_rightVertical (B := B) (H := H) hre h1
    rw [heq, sub_self] at hsub
    have hzero : B⁻¹ + t * (H - B⁻¹) - w.im = 0 := by
      simpa using congrArg Complex.im hsub.symm
    apply htne
    rw [eq_div_iff hk.ne']
    linarith
  rcases le_or_gt t 2 with h2 | h2
  · have him := congrArg Complex.im heq
    rw [thetaBoundary_of_one_lt_of_le_two h1 h2, thetaBoundarySegment2_im] at him
    linarith
  rcases le_or_gt t 3 with h3 | h3
  · have hre' := congrArg Complex.re heq
    rw [thetaBoundary_of_two_lt_of_le_three h2 h3, thetaBoundarySegment3,
      AffineMap.lineMap_apply_module] at hre'
    simp only [Complex.add_re, Complex.real_smul, Complex.neg_re, Complex.one_re,
      Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, zero_mul] at hre'
    rw [hre] at hre'
    linarith
  rcases le_or_gt t 4 with h4 | h4
  · have hreCurve := (abs_le.mp (abs_re_thetaBoundary_le_one
        (B := B) (H := H) hB ht)).2
    have hleft : (thetaBoundary B H t).re ≤ 0 := by
      rw [thetaBoundary_of_three_lt_of_le_four h3 h4, thetaBoundarySegment4]
      exact (thetaPaperCuspPoint_sub_two_re_mem_Icc hB
        (x := (3 - t) / 2) (by linarith) (by linarith)).2
    rw [heq, hre] at hleft
    linarith
  rcases le_or_gt t 5 with h5 | h5
  · have hcurveNorm := congrArg norm heq
    rw [thetaBoundary_of_four_lt_of_le_five h4 h5, thetaBoundarySegment5,
      norm_circleMap_zero, abs_one] at hcurveNorm
    linarith
  · have himCurve : (thetaBoundary B H t).im ≤ B⁻¹ := by
      rw [thetaBoundary_of_five_lt h5, thetaBoundarySegment6]
      exact thetaPaperCuspPoint_im_le_inv hBpos
    rw [heq] at himCurve
    linarith

private theorem slit_branch_rightVertical {B H t : ℝ} {w : ℂ}
    (hB : 1 / 2 < B) (hre : w.re = 1) (ht : t ∈ Icc (0 : ℝ) 6)
    (hne : thetaBoundary B H t ≠ w) :
    (thetaBoundary B H t - w) * (-1) ∈ Complex.slitPlane := by
  have hre0 : 0 ≤ (w - thetaBoundary B H t).re := by
    rw [Complex.sub_re, hre]
    linarith [(abs_le.mp (abs_re_thetaBoundary_le_one (B := B) (H := H) hB ht)).2]
  rw [mul_neg_one, neg_sub, Complex.mem_slitPlane_iff]
  rcases eq_or_ne (w - thetaBoundary B H t).im 0 with him0 | him0
  · rcases lt_or_eq_of_le hre0 with hpos | hzero
    · exact Or.inl hpos
    · exact absurd (sub_eq_zero.mp (Complex.ext (by simpa using hzero.symm)
          (by simpa using him0))).symm hne
  · exact Or.inr him0

private theorem log_eps_I_sub_log_neg_eps_I {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Complex.log ((epsilon : ℂ) * I) -
        Complex.log (((-epsilon : ℝ) : ℂ) * I) =
      (Real.pi : ℂ) * I := by
  rw [show ((-epsilon : ℝ) : ℂ) * I = (epsilon : ℂ) * -I by push_cast; ring,
    Complex.log_ofReal_mul hepsilon I_ne_zero,
    Complex.log_ofReal_mul hepsilon (neg_ne_zero.mpr I_ne_zero),
    Complex.log_I, Complex.log_neg_I]
  ring

/-! ### The clockwise unit-circle side -/

private def thetaArcSpeed (B : ℝ) : ℝ :=
  Real.pi - 2 * thetaCuspCutAngle B

private theorem thetaArcSpeed_pos {B : ℝ} (hB : 1 / 2 < B) :
    0 < thetaArcSpeed B := by
  unfold thetaArcSpeed
  linarith [two_mul_thetaCuspCutAngle_lt_pi hB]

private theorem thetaBoundarySegment5_angle (B t : ℝ) :
    thetaBoundarySegment5 B t = circleMap 0 1
      ((Real.pi - thetaCuspCutAngle B) - (t - 4) * thetaArcSpeed B) := by
  simp only [thetaBoundarySegment5, thetaArcSpeed]
  congr 1
  ring

/-- The active unit-circle side is traversed injectively. -/
theorem thetaBoundary_unitArc_injOn {B H : ℝ} (hB : 1 / 2 < B) :
    InjOn (thetaBoundary B H) (Icc (4 : ℝ) 5) := by
  have hBpos : 0 < B := by linarith
  have ha0 := thetaCuspCutAngle_pos hBpos
  have hp := thetaArcSpeed_pos hB
  have hapi : thetaCuspCutAngle B < Real.pi := by
    linarith [two_mul_thetaCuspCutAngle_lt_pi hB]
  have hcm : InjOn (circleMap 0 1) (Ioc (0 : ℝ) (2 * Real.pi)) := by
    rw [← uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    exact injOn_circleMap_of_abs_sub_le one_ne_zero
      (by rw [zero_sub, abs_neg, abs_of_pos (by positivity)])
  have hangle : ∀ {t : ℝ}, t ∈ Icc (4 : ℝ) 5 →
      (Real.pi - thetaCuspCutAngle B) - (t - 4) * thetaArcSpeed B ∈
        Ioc (0 : ℝ) (2 * Real.pi) := by
    intro t ht
    have hu0 : 0 ≤ t - 4 := sub_nonneg.mpr ht.1
    have hu1 : t - 4 ≤ 1 := by
      rw [sub_le_iff_le_add]
      norm_num
      exact ht.2
    have hm0 : 0 ≤ (t - 4) * thetaArcSpeed B := mul_nonneg hu0 hp.le
    have hm1 : (t - 4) * thetaArcSpeed B ≤ thetaArcSpeed B :=
      mul_le_of_le_one_left hp.le hu1
    constructor
    · dsimp [thetaArcSpeed] at hm1 ⊢
      linarith
    · dsimp [thetaArcSpeed] at hm0 ⊢
      linarith [Real.pi_pos]
  intro s hs t ht heq
  rw [eqOn_thetaBoundarySegment5 B H hBpos hs,
    eqOn_thetaBoundarySegment5 B H hBpos ht,
    thetaBoundarySegment5_angle, thetaBoundarySegment5_angle] at heq
  have hang := hcm (hangle hs) (hangle ht) heq
  have hm : (s - t) * thetaArcSpeed B = 0 := by
    linear_combination -hang
  rcases mul_eq_zero.mp hm with hst | hp0
  · linarith
  · exact ((thetaArcSpeed_pos hB).ne' hp0).elim

private theorem thetaBoundary_ne_unitArc {B H t t₀ : ℝ}
    (hB : 1 / 2 < B) (hBH : B⁻¹ < H) (hH : 1 < H)
    (ht₀ : t₀ ∈ Ioo (4 : ℝ) 5) (ht : t ∈ Icc (0 : ℝ) 6)
    (htne : t ≠ t₀) :
    thetaBoundary B H t ≠ thetaBoundary B H t₀ := by
  have hBpos : 0 < B := by linarith
  have ht₀cc : t₀ ∈ Icc (4 : ℝ) 5 := ⟨ht₀.1.le, ht₀.2.le⟩
  have hnorm₀ : ‖thetaBoundary B H t₀‖ = 1 := by
    rw [eqOn_thetaBoundarySegment5 B H hBpos ht₀cc,
      thetaBoundarySegment5, norm_circleMap_zero, abs_one]
  intro heq
  rcases le_or_gt t 1 with h1 | h1
  · have hre : (thetaBoundary B H t).re = 1 := by
      rw [thetaBoundary_of_le_one h1, thetaBoundarySegment1,
        AffineMap.lineMap_apply_module]
      simp
    have himpos := thetaBoundary_im_pos hB hBH (by
      rwa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)])
    have hnormt : ‖thetaBoundary B H t‖ = 1 := by rw [heq, hnorm₀]
    have hsq := Complex.sq_norm (thetaBoundary B H t)
    rw [hnormt, Complex.normSq_apply, hre] at hsq
    nlinarith
  rcases le_or_gt t 2 with h2 | h2
  · have him := thetaBoundarySegment2_im H t
    have hnormSeg : ‖thetaBoundarySegment2 H t‖ = 1 := by
      rw [← thetaBoundary_of_one_lt_of_le_two (B := B) h1 h2, heq, hnorm₀]
    have himle := Complex.im_le_norm (thetaBoundarySegment2 H t)
    rw [him, hnormSeg] at himle
    linarith
  rcases le_or_gt t 3 with h3 | h3
  · have hre : (thetaBoundary B H t).re = -1 := by
      rw [thetaBoundary_of_two_lt_of_le_three h2 h3, thetaBoundarySegment3,
        AffineMap.lineMap_apply_module]
      simp
      ring
    have himpos := thetaBoundary_im_pos hB hBH (by
      rwa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)])
    have hnormt : ‖thetaBoundary B H t‖ = 1 := by rw [heq, hnorm₀]
    have hsq := Complex.sq_norm (thetaBoundary B H t)
    rw [hnormt, Complex.normSq_apply, hre] at hsq
    nlinarith
  rcases le_or_gt t 4 with h4 | h4
  · have hsq : Complex.normSq (thetaBoundary B H t) = 1 := by
      rw [heq, ← Complex.sq_norm, hnorm₀]
      norm_num
    rw [thetaBoundary_of_three_lt_of_le_four h3 h4, thetaBoundarySegment4] at hsq
    have hformula := thetaPaperCuspPoint_sub_two_normSq_sub_one
      (B := B) (x := (3 - t) / 2) hBpos
    have hden : 0 < ((3 - t) / 2) ^ 2 + B ^ 2 := by positivity
    have ht4 : t = 4 := by
      rw [hsq] at hformula
      norm_num at hformula
      field_simp [hden.ne'] at hformula
      linarith
    subst t
    exact htne (thetaBoundary_unitArc_injOn (B := B) (H := H) hB
      (by norm_num) ht₀cc heq)
  rcases le_or_gt t 5 with h5 | h5
  · exact htne (thetaBoundary_unitArc_injOn (B := B) (H := H) hB
      ⟨h4.le, h5⟩ ht₀cc heq)
  · have hsq : Complex.normSq (thetaBoundary B H t) = 1 := by
      rw [heq, ← Complex.sq_norm, hnorm₀]
      norm_num
    rw [thetaBoundary_of_five_lt h5, thetaBoundarySegment6] at hsq
    have hformula := thetaPaperCuspPoint_normSq_sub_one
      (B := B) (x := (6 - t) / 2) hBpos
    have hden : 0 < ((6 - t) / 2) ^ 2 + B ^ 2 := by positivity
    have ht5 : t = 5 := by
      rw [hsq] at hformula
      norm_num at hformula
      field_simp [hden.ne'] at hformula
      linarith
    subst t
    exact htne (thetaBoundary_unitArc_injOn (B := B) (H := H) hB
      (by norm_num) ht₀cc heq)

private theorem slit_branch_unitArc {B H t : ℝ} {w : ℂ}
    (hB : 1 / 2 < B) (hBH : B⁻¹ < H) (hH : 1 < H)
    (hnorm : ‖w‖ = 1) (him : 0 < w.im) (ht : t ∈ Icc (0 : ℝ) 6)
    (hne : thetaBoundary B H t ≠ w) :
    (thetaBoundary B H t - w) * w⁻¹ ∈ Complex.slitPlane := by
  have hw0 : w ≠ 0 := fun h ↦ by rw [h, norm_zero] at hnorm; norm_num at hnorm
  by_contra hmem
  rw [Complex.mem_slitPlane_iff] at hmem
  push Not at hmem
  obtain ⟨hre0, him0⟩ := hmem
  set x := ((thetaBoundary B H t - w) * w⁻¹).re with hx
  have hxeq : (thetaBoundary B H t - w) * w⁻¹ = (x : ℂ) :=
    Complex.ext rfl (by simpa using him0)
  have hcurve : thetaBoundary B H t = (1 + (x : ℂ)) * w := by
    have hm := congrArg (· * w) hxeq
    simp only [inv_mul_cancel_right₀ hw0] at hm
    linear_combination hm
  rcases le_or_gt 0 (1 + x) with hpos | hneg
  · have hn := congrArg norm hcurve
    rw [norm_mul, hnorm, mul_one,
      show (1 + (x : ℂ)) = ((1 + x : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos] at hn
    have hge := one_le_norm_thetaBoundary (B := B) (H := H) hB hH ht
    have hx0 : x = 0 := le_antisymm hre0 (by rw [hn] at hge; linarith)
    apply hne
    rw [hcurve, hx0]
    push_cast
    ring
  · have hi := congrArg Complex.im hcurve
    rw [show (1 + (x : ℂ)) * w = ((1 + x : ℝ) : ℂ) * w by push_cast; ring] at hi
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero] at hi
    have himCurve := thetaBoundary_im_pos hB hBH (by
      rwa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)])
    nlinarith [mul_neg_of_neg_of_pos hneg him]

private theorem norm_thetaBoundary_sub_unitArc {B H t t₀ : ℝ}
    (hB : 0 < B) (ht : t ∈ Icc (4 : ℝ) 5) (ht₀ : t₀ ∈ Icc (4 : ℝ) 5) :
    ‖thetaBoundary B H t - thetaBoundary B H t₀‖ =
      2 * |Real.sin ((t - t₀) * (thetaArcSpeed B / 2))| := by
  rw [eqOn_thetaBoundarySegment5 B H hB ht,
    eqOn_thetaBoundarySegment5 B H hB ht₀,
    thetaBoundarySegment5_angle, thetaBoundarySegment5_angle, ← Complex.dist_eq,
    TauCeti.dist_circleMap_eq_two_mul_abs_sin]
  norm_num
  rw [show (((t₀ - 4) * thetaArcSpeed B - (t - 4) * thetaArcSpeed B) / 2) =
        -((t - t₀) * (thetaArcSpeed B / 2)) by ring,
    Real.sin_neg, abs_neg]

private theorem thetaBoundary_sub_mul_inv_unitArc {B H t₀ xi : ℝ}
    (hB : 0 < B) (ht₀ : t₀ ∈ Icc (4 : ℝ) 5)
    (hxi : t₀ + xi ∈ Icc (4 : ℝ) 5) :
    (thetaBoundary B H (t₀ + xi) - thetaBoundary B H t₀) *
        (thetaBoundary B H t₀)⁻¹ =
      -2 * ((Real.sin (xi * (thetaArcSpeed B / 2)) : ℝ) : ℂ) * I *
        Complex.exp (-(((xi * (thetaArcSpeed B / 2) : ℝ) : ℂ) * I)) := by
  rw [eqOn_thetaBoundarySegment5 B H hB hxi,
    eqOn_thetaBoundarySegment5 B H hB ht₀,
    thetaBoundarySegment5_angle, thetaBoundarySegment5_angle]
  simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
  rw [TauCeti.exp_mul_I_sub_exp_mul_I,
    show (((Real.pi - thetaCuspCutAngle B) - (t₀ + xi - 4) * thetaArcSpeed B) -
        ((Real.pi - thetaCuspCutAngle B) - (t₀ - 4) * thetaArcSpeed B)) / 2 =
          -(xi * (thetaArcSpeed B / 2)) by ring,
    Real.sin_neg, ← Complex.exp_neg]
  have hexp :
      ((((Real.pi - thetaCuspCutAngle B - (t₀ + xi - 4) * thetaArcSpeed B) +
          (Real.pi - thetaCuspCutAngle B - (t₀ - 4) * thetaArcSpeed B)) / 2 : ℝ) : ℂ) * I +
        -(((Real.pi - thetaCuspCutAngle B - (t₀ - 4) * thetaArcSpeed B : ℝ) : ℂ) * I) =
      -(((xi * (thetaArcSpeed B / 2) : ℝ) : ℂ) * I) := by
    push_cast
    ring
  calc
    2 * ((-Real.sin (xi * (thetaArcSpeed B / 2)) : ℝ) : ℂ) * I *
          Complex.exp
            (((((Real.pi - thetaCuspCutAngle B - (t₀ + xi - 4) * thetaArcSpeed B) +
              (Real.pi - thetaCuspCutAngle B - (t₀ - 4) * thetaArcSpeed B)) / 2 : ℝ) : ℂ) * I) *
          Complex.exp
            (-(((Real.pi - thetaCuspCutAngle B - (t₀ - 4) * thetaArcSpeed B : ℝ) : ℂ) * I)) =
        -2 * ((Real.sin (xi * (thetaArcSpeed B / 2)) : ℝ) : ℂ) * I *
          (Complex.exp
            (((((Real.pi - thetaCuspCutAngle B - (t₀ + xi - 4) * thetaArcSpeed B) +
              (Real.pi - thetaCuspCutAngle B - (t₀ - 4) * thetaArcSpeed B)) / 2 : ℝ) : ℂ) * I) *
           Complex.exp
            (-(((Real.pi - thetaCuspCutAngle B - (t₀ - 4) * thetaArcSpeed B : ℝ) : ℂ) * I))) := by
          push_cast
          ring
    _ = -2 * ((Real.sin (xi * (thetaArcSpeed B / 2)) : ℝ) : ℂ) * I *
          Complex.exp
            ((((((Real.pi - thetaCuspCutAngle B - (t₀ + xi - 4) * thetaArcSpeed B) +
              (Real.pi - thetaCuspCutAngle B - (t₀ - 4) * thetaArcSpeed B)) / 2 : ℝ) : ℂ) * I) +
              -(((Real.pi - thetaCuspCutAngle B - (t₀ - 4) * thetaArcSpeed B : ℝ) : ℂ) * I)) := by
          rw [Complex.exp_add]
    _ = _ := by rw [hexp]

private theorem log_sub_log_unitArc {B H t₀ delta : ℝ}
    (hB : 1 / 2 < B) (ht₀ : t₀ ∈ Icc (4 : ℝ) 5)
    (hdelta : 0 < delta) (hleft : 4 ≤ t₀ - delta)
    (hright : t₀ + delta ≤ 5) :
    Complex.log ((thetaBoundary B H (t₀ - delta) - thetaBoundary B H t₀) *
        (thetaBoundary B H t₀)⁻¹) -
      Complex.log ((thetaBoundary B H (t₀ + delta) - thetaBoundary B H t₀) *
        (thetaBoundary B H t₀)⁻¹) =
      (((Real.pi + delta * thetaArcSpeed B : ℝ) : ℂ) * I) := by
  have hBpos : 0 < B := by linarith
  have hp := thetaArcSpeed_pos hB
  have hdeltaBound : delta * (thetaArcSpeed B / 2) < Real.pi / 2 := by
    have hdeltaOne : delta < 1 := by linarith [ht₀.1, ht₀.2]
    have hpPi : thetaArcSpeed B < Real.pi := by
      unfold thetaArcSpeed
      have ha := thetaCuspCutAngle_pos hBpos
      linarith
    nlinarith [Real.pi_pos]
  have hsin : 0 < Real.sin (delta * (thetaArcSpeed B / 2)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hL := thetaBoundary_sub_mul_inv_unitArc (B := B) (H := H) (xi := -delta)
    hBpos ht₀ ⟨by linarith, by linarith [ht₀.2]⟩
  have hR := thetaBoundary_sub_mul_inv_unitArc (B := B) (H := H) (xi := delta)
    hBpos ht₀ ⟨by linarith [ht₀.1], hright⟩
  rw [show (-delta) * (thetaArcSpeed B / 2) =
      -(delta * (thetaArcSpeed B / 2)) by ring] at hL
  simp only [Real.sin_neg, Complex.ofReal_neg, neg_mul, neg_neg] at hL
  have hL' :
      (thetaBoundary B H (t₀ - delta) - thetaBoundary B H t₀) *
          (thetaBoundary B H t₀)⁻¹ =
        (2 : ℂ) * (Real.sin (delta * (thetaArcSpeed B / 2)) : ℝ) * I *
          Complex.exp (((delta * (thetaArcSpeed B / 2) : ℝ) : ℂ) * I) := by
    simpa [sub_eq_add_neg] using hL
  rw [hL', hR]
  have hphaseL :
      (2 : ℂ) * (Real.sin (delta * (thetaArcSpeed B / 2)) : ℝ) * I *
          Complex.exp (((delta * (thetaArcSpeed B / 2) : ℝ) : ℂ) * I) =
        ((2 * Real.sin (delta * (thetaArcSpeed B / 2)) : ℝ) : ℂ) *
          Complex.exp ((((Real.pi / 2 + delta * (thetaArcSpeed B / 2) : ℝ) : ℂ) * I)) := by
    rw [show (((Real.pi / 2 + delta * (thetaArcSpeed B / 2) : ℝ) : ℂ) * I) =
        (Real.pi : ℂ) / 2 * I +
          ((delta * (thetaArcSpeed B / 2) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_div_two_mul_I]
    push_cast
    ring
  have hphaseR :
      (-2 : ℂ) * (Real.sin (delta * (thetaArcSpeed B / 2)) : ℝ) * I *
          Complex.exp (-(((delta * (thetaArcSpeed B / 2) : ℝ) : ℂ) * I)) =
        ((2 * Real.sin (delta * (thetaArcSpeed B / 2)) : ℝ) : ℂ) *
          Complex.exp (((-(Real.pi / 2 + delta * (thetaArcSpeed B / 2)) : ℝ) : ℂ) * I) := by
    rw [show (((-(Real.pi / 2 + delta * (thetaArcSpeed B / 2)) : ℝ) : ℂ) * I) =
        (-(Real.pi : ℂ) / 2) * I +
          -(((delta * (thetaArcSpeed B / 2) : ℝ) : ℂ) * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg_pi_div_two_mul_I]
    push_cast
    ring
  have hxpos : 0 < delta * (thetaArcSpeed B / 2) := by positivity
  rw [hphaseL, hphaseR,
    Complex.log_ofReal_mul (by linarith) (Complex.exp_ne_zero _),
    Complex.log_ofReal_mul (by linarith) (Complex.exp_ne_zero _),
    Complex.log_exp (by simp; nlinarith [Real.pi_pos, hxpos])
      (by simp; nlinarith [Real.pi_pos, hdeltaBound]),
    Complex.log_exp (by simp; nlinarith [Real.pi_pos, hdeltaBound])
      (by simp; nlinarith [Real.pi_pos, hxpos])]
  push_cast
  ring

private def thetaArcExcisionHalfWidth (B epsilon : ℝ) : ℝ :=
  2 * Real.arcsin (epsilon / 2) / thetaArcSpeed B

private theorem thetaArcExcisionHalfWidth_spec {B epsilon m : ℝ}
    (hB : 1 / 2 < B) (hm0 : 0 < m) (hm1 : m ≤ 1) (hepsilon : 0 < epsilon)
    (hepsilonm : epsilon < 2 * Real.sin (m * (thetaArcSpeed B / 2))) :
    0 < thetaArcExcisionHalfWidth B epsilon ∧
      thetaArcExcisionHalfWidth B epsilon < m ∧
      2 * Real.sin (thetaArcExcisionHalfWidth B epsilon *
        (thetaArcSpeed B / 2)) = epsilon := by
  have hBpos : 0 < B := by linarith
  have hp := thetaArcSpeed_pos hB
  have hpPi : thetaArcSpeed B < Real.pi := by
    unfold thetaArcSpeed
    linarith [thetaCuspCutAngle_pos hBpos]
  have harg0 : 0 < m * (thetaArcSpeed B / 2) := by positivity
  have hargPi : m * (thetaArcSpeed B / 2) < Real.pi / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hm1 hp.le, Real.pi_pos]
  have hsinpos := Real.sin_pos_of_pos_of_lt_pi harg0 (by linarith [Real.pi_pos])
  have hsinle : 2 * Real.sin (m * (thetaArcSpeed B / 2)) ≤ (2 : ℝ) :=
    by nlinarith [Real.sin_le_one (m * (thetaArcSpeed B / 2))]
  have hepsilonTwo : epsilon < 2 := hepsilonm.trans_le hsinle
  have hasinpos : 0 < Real.arcsin (epsilon / 2) :=
    Real.arcsin_pos.mpr (by linarith)
  have hasinlt : Real.arcsin (epsilon / 2) < m * (thetaArcSpeed B / 2) := by
    have hmono : Real.arcsin (epsilon / 2) <
        Real.arcsin (Real.sin (m * (thetaArcSpeed B / 2))) :=
      Real.arcsin_lt_arcsin (by linarith) (by linarith) (Real.sin_le_one _)
    rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) hargPi.le] at hmono
  have hdeltaPos : 0 < thetaArcExcisionHalfWidth B epsilon := by
    unfold thetaArcExcisionHalfWidth
    positivity
  have hdeltaLt : thetaArcExcisionHalfWidth B epsilon < m := by
    unfold thetaArcExcisionHalfWidth
    rw [div_lt_iff₀ hp]
    nlinarith
  refine ⟨hdeltaPos, hdeltaLt, ?_⟩
  have hmul : thetaArcExcisionHalfWidth B epsilon * (thetaArcSpeed B / 2) =
      Real.arcsin (epsilon / 2) := by
    unfold thetaArcExcisionHalfWidth
    field_simp [hp.ne']
  rw [hmul, Real.sin_arcsin (by linarith) (by linarith)]
  ring

private theorem lt_norm_thetaBoundary_sub_unitArc_of_far {B H t t₀ delta : ℝ}
    (hB : 1 / 2 < B) (ht : t ∈ Icc (4 : ℝ) 5)
    (ht₀ : t₀ ∈ Icc (4 : ℝ) 5) (hdelta : 0 < delta)
    (hfar : delta < |t - t₀|) :
    2 * Real.sin (delta * (thetaArcSpeed B / 2)) <
      ‖thetaBoundary B H t - thetaBoundary B H t₀‖ := by
  have hBpos : 0 < B := by linarith
  have hp := thetaArcSpeed_pos hB
  have hpPi : thetaArcSpeed B < Real.pi := by
    unfold thetaArcSpeed
    linarith [thetaCuspCutAngle_pos hBpos]
  have habs : |t - t₀| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [ht.1, ht₀.2], by linarith [ht.2, ht₀.1]⟩
  rw [norm_thetaBoundary_sub_unitArc hBpos ht ht₀,
    Real.abs_sin_eq_sin_abs_of_abs_le_pi (by
      rw [abs_mul, abs_of_pos (by positivity : 0 < thetaArcSpeed B / 2)]
      nlinarith [Real.pi_pos]),
    abs_mul, abs_of_pos (by positivity : 0 < thetaArcSpeed B / 2)]
  have hmono : Real.sin (delta * (thetaArcSpeed B / 2)) <
      Real.sin (|t - t₀| * (thetaArcSpeed B / 2)) := by
    refine Real.strictMonoOn_sin
      ⟨by nlinarith [Real.pi_pos], by nlinarith [habs, Real.pi_pos]⟩
      ⟨by nlinarith [abs_nonneg (t - t₀), Real.pi_pos],
        by nlinarith [habs, Real.pi_pos]⟩
      (mul_lt_mul_of_pos_right hfar (by positivity))
  linarith

private theorem norm_thetaBoundary_sub_unitArc_le_of_near {B H t t₀ delta : ℝ}
    (hB : 1 / 2 < B) (ht : t ∈ Icc (4 : ℝ) 5)
    (ht₀ : t₀ ∈ Icc (4 : ℝ) 5) (hdelta1 : delta ≤ 1)
    (hnear : |t - t₀| ≤ delta) :
    ‖thetaBoundary B H t - thetaBoundary B H t₀‖ ≤
      2 * Real.sin (delta * (thetaArcSpeed B / 2)) := by
  have hBpos : 0 < B := by linarith
  have hp := thetaArcSpeed_pos hB
  have hpPi : thetaArcSpeed B < Real.pi := by
    unfold thetaArcSpeed
    linarith [thetaCuspCutAngle_pos hBpos]
  have hdelta0 : 0 ≤ delta := (abs_nonneg _).trans hnear
  have habs : |t - t₀| ≤ 1 := hnear.trans hdelta1
  rw [norm_thetaBoundary_sub_unitArc hBpos ht ht₀,
    Real.abs_sin_eq_sin_abs_of_abs_le_pi (by
      rw [abs_mul, abs_of_pos (by positivity : 0 < thetaArcSpeed B / 2)]
      nlinarith [Real.pi_pos]),
    abs_mul, abs_of_pos (by positivity : 0 < thetaArcSpeed B / 2)]
  have hmono : Real.sin (|t - t₀| * (thetaArcSpeed B / 2)) ≤
      Real.sin (delta * (thetaArcSpeed B / 2)) := by
    refine Real.sin_le_sin_of_le_of_le_pi_div_two
      (by nlinarith [abs_nonneg (t - t₀), Real.pi_pos])
      (by nlinarith [hdelta1, Real.pi_pos])
      (mul_le_mul_of_nonneg_right hnear (by positivity))
  linarith

private theorem truncated_integral_spec_unitArc {B H t₀ epsilon r m : ℝ}
    (hB : 1 / 2 < B) (hBH : B⁻¹ < H) (hH : 1 < H)
    (ht₀ : t₀ ∈ Ioo (4 : ℝ) 5)
    (hr0 : 0 < r) (hrLeft : r < t₀ - 4) (hrRight : r < 5 - t₀)
    (hm0 : 0 < m)
    (hm : ∀ t ∈ Icc (0 : ℝ) 6,
      (∀ ti ∈ ({t₀} : Finset ℝ), t ∉ Ioo (ti - r) (ti + r)) →
      m ≤ ‖thetaBoundary B H t - thetaBoundary B H t₀‖)
    (hepsilon : 0 < epsilon) (hepsilonM : epsilon < m)
    (hepsilonChord : epsilon < 2 * Real.sin (r * (thetaArcSpeed B / 2))) :
    IntervalIntegrable (fun t ↦ if epsilon <
        ‖thetaBoundary B H t - thetaBoundary B H t₀‖
      then (thetaBoundary B H t - thetaBoundary B H t₀)⁻¹ *
        deriv (thetaBoundary B H) t else 0) volume 0 6 ∧
    ∫ t in (0 : ℝ)..6, (if epsilon <
        ‖thetaBoundary B H t - thetaBoundary B H t₀‖
      then (thetaBoundary B H t - thetaBoundary B H t₀)⁻¹ *
        deriv (thetaBoundary B H) t else 0) =
      (((Real.pi + thetaArcExcisionHalfWidth B epsilon * thetaArcSpeed B : ℝ) : ℂ) * I) := by
  have hBpos : 0 < B := by linarith
  have hr1 : r ≤ 1 := by linarith [ht₀.1, ht₀.2]
  obtain ⟨hdelta0, hdeltaR, hchord⟩ :=
    thetaArcExcisionHalfWidth_spec hB hr0 hr1 hepsilon hepsilonChord
  set delta := thetaArcExcisionHalfWidth B epsilon with hdeltaDef
  have hleft : 4 ≤ t₀ - delta := by linarith
  have hright : t₀ + delta ≤ 5 := by linarith
  have hnorm₀ : ‖thetaBoundary B H t₀‖ = 1 := by
    rw [eqOn_thetaBoundarySegment5 B H hBpos ⟨ht₀.1.le, ht₀.2.le⟩,
      thetaBoundarySegment5, norm_circleMap_zero, abs_one]
  have him₀ := thetaBoundary_im_pos (B := B) (H := H) (t := t₀) hB hBH (by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)]
    exact ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩)
  have hw0 : thetaBoundary B H t₀ ≠ 0 := by
    intro hzero
    have := congrArg norm hzero
    rw [hnorm₀, norm_zero] at this
    norm_num at this
  obtain ⟨hint, hval⟩ := truncated_integral_spec_of_slit_branch
    (gamma := thetaBoundary B H) (A := 0) (C := 6) (t₀ := t₀)
    (delta := delta) (epsilon := epsilon) (w := thetaBoundary B H t₀)
    (c := (thetaBoundary B H t₀)⁻¹)
    (isPwC1ImmersionOn_thetaBoundary hB hBH).isPiecewiseC1On thetaBoundary_closed
    (inv_ne_zero hw0)
    (by linarith [ht₀.1]) hdelta0 (by linarith [ht₀.2])
    (fun t ht htw ↦ slit_branch_unitArc hB hBH hH hnorm₀ him₀ ht
      (thetaBoundary_ne_unitArc hB hBH hH ht₀ ht fun h ↦ htw (by
        rw [h]
        exact ⟨by linarith, by linarith⟩)))
    (fun s hs ↦ by
      by_cases hfar : s ≤ t₀ - r
      · exact hepsilonM.trans_le (hm s ⟨hs.1.le, by linarith [hs.2, ht₀.2]⟩
          (fun ti hti ↦ by
            simp only [Finset.mem_singleton] at hti
            subst ti
            exact fun hmem ↦ (not_lt_of_ge hfar) hmem.1))
      · rw [← hchord]
        refine lt_norm_thetaBoundary_sub_unitArc_of_far hB
          ⟨by linarith [not_le.mp hfar, hrLeft], by linarith [hs.2, ht₀.2]⟩
          ⟨ht₀.1.le, ht₀.2.le⟩ hdelta0 ?_
        rw [abs_sub_comm, abs_of_pos (by linarith [hs.2])]
        linarith [hs.2])
    (fun s hs ↦ by
      by_cases hfar : t₀ + r ≤ s
      · exact hepsilonM.trans_le (hm s ⟨by linarith [hs.1, ht₀.1], hs.2.le⟩
          (fun ti hti ↦ by
            simp only [Finset.mem_singleton] at hti
            subst ti
            exact fun hmem ↦ (not_lt_of_ge hfar) hmem.2))
      · rw [← hchord]
        refine lt_norm_thetaBoundary_sub_unitArc_of_far hB
          ⟨by linarith [hs.1, ht₀.1], by linarith [not_le.mp hfar, hrRight]⟩
          ⟨ht₀.1.le, ht₀.2.le⟩ hdelta0 ?_
        rw [abs_of_pos (by linarith [hs.1])]
        linarith [hs.1])
    (fun s hs ↦ by
      rw [← hchord]
      exact norm_thetaBoundary_sub_unitArc_le_of_near hB
        ⟨by linarith [hs.1, hleft], by linarith [hs.2, hright]⟩
        ⟨ht₀.1.le, ht₀.2.le⟩ (hdeltaR.trans_le hr1).le
        (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩))
  refine ⟨hint, ?_⟩
  rw [hval, log_sub_log_unitArc hB ⟨ht₀.1.le, ht₀.2.le⟩
    hdelta0 hleft hright]

private theorem tendsto_unitArc_index_value {B : ℝ} (hB : 1 / 2 < B) :
    Tendsto (fun epsilon : ℝ ↦
      (((Real.pi + thetaArcExcisionHalfWidth B epsilon * thetaArcSpeed B : ℝ) : ℂ) * I))
      (𝓝[>] 0) (𝓝 ((Real.pi : ℂ) * I)) := by
  have hp0 : thetaArcSpeed B ≠ 0 := (thetaArcSpeed_pos hB).ne'
  have hc : Continuous (fun epsilon : ℝ ↦
      (((Real.pi + thetaArcExcisionHalfWidth B epsilon * thetaArcSpeed B : ℝ) : ℂ) * I)) := by
    unfold thetaArcExcisionHalfWidth
    fun_prop
  simpa [thetaArcExcisionHalfWidth, Real.arcsin_zero, hp0] using
    (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- The Cauchy principal value at a point of the active clockwise unit side is `π i`. -/
theorem hasCauchyPVAt_thetaBoundary_unitArc {B H t₀ : ℝ}
    (hB : 1 / 2 < B) (hBH : B⁻¹ < H) (hH : 1 < H)
    (ht₀ : t₀ ∈ Ioo (4 : ℝ) 5) :
    HasCauchyPVAt (thetaBoundary B H) 0 6
      (fun z ↦ (z - thetaBoundary B H t₀)⁻¹) (thetaBoundary B H t₀)
      ((Real.pi : ℂ) * I) := by
  have hBpos : 0 < B := by linarith
  set r : ℝ := min (t₀ - 4) (5 - t₀) / 2 with hrDef
  have hr0 : 0 < r := by
    rw [hrDef]
    exact div_pos (lt_min (by linarith [ht₀.1]) (by linarith [ht₀.2])) two_pos
  have hrLeft : r < t₀ - 4 := by
    rw [hrDef]
    have := min_le_left (t₀ - 4) (5 - t₀)
    nlinarith [ht₀.1]
  have hrRight : r < 5 - t₀ := by
    rw [hrDef]
    have := min_le_right (t₀ - 4) (5 - t₀)
    nlinarith [ht₀.2]
  have hcomplete : ∀ t ∈ Icc (0 : ℝ) 6,
      thetaBoundary B H t = thetaBoundary B H t₀ → t ∈ ({t₀} : Finset ℝ) := by
    intro t ht heq
    simp only [Finset.mem_singleton]
    by_contra htne
    exact thetaBoundary_ne_unitArc hB hBH hH ht₀ ht htne heq
  obtain ⟨m, hm0, hm⟩ := exists_complement_windows_dist_lower_bound
    (continuous_thetaBoundary hBpos).continuousOn hcomplete (fun _ ↦ r)
    (fun t ht ↦ by simpa using hr0)
  set chord : ℝ := 2 * Real.sin (r * (thetaArcSpeed B / 2)) with hchordDef
  have hr1 : r ≤ 1 := by linarith [hrLeft, hrRight, ht₀.1, ht₀.2]
  have hchord0 : 0 < chord := by
    rw [hchordDef]
    have hp := thetaArcSpeed_pos hB
    have hpPi : thetaArcSpeed B < Real.pi := by
      unfold thetaArcSpeed
      linarith [thetaCuspCutAngle_pos hBpos]
    exact mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by nlinarith [Real.pi_pos]))
  set b := min m chord with hbDef
  have hb0 : 0 < b := by rw [hbDef]; positivity
  have hIoo : Ioo (0 : ℝ) b ∈ 𝓝[>] (0 : ℝ) := by
    rw [← Ioi_inter_Iio]
    exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hb0))
  have hspec : ∀ epsilon ∈ Ioo (0 : ℝ) b,
      IntervalIntegrable (fun t ↦ if epsilon <
          ‖thetaBoundary B H t - thetaBoundary B H t₀‖
        then (thetaBoundary B H t - thetaBoundary B H t₀)⁻¹ *
          deriv (thetaBoundary B H) t else 0) volume 0 6 ∧
      ∫ t in (0 : ℝ)..6, (if epsilon <
          ‖thetaBoundary B H t - thetaBoundary B H t₀‖
        then (thetaBoundary B H t - thetaBoundary B H t₀)⁻¹ *
          deriv (thetaBoundary B H) t else 0) =
        (((Real.pi + thetaArcExcisionHalfWidth B epsilon * thetaArcSpeed B : ℝ) : ℂ) * I) := by
    intro epsilon hepsilon
    apply truncated_integral_spec_unitArc hB hBH hH ht₀ hr0 hrLeft hrRight hm0 hm
      hepsilon.1
    · exact hepsilon.2.trans_le (min_le_left _ _)
    · rw [← hchordDef]
      exact hepsilon.2.trans_le (min_le_right _ _)
  exact HasCauchyPVAt.of_tendsto (tendsto_unitArc_index_value hB)
    (eventually_of_mem hIoo hspec)

/-- Every point of the active clockwise unit-circle side has winding weight `1/2`. -/
@[simp]
theorem windingNumber_thetaBoundary_unitArc {B H t₀ : ℝ}
    (hB : 1 / 2 < B) (hBH : B⁻¹ < H) (hH : 1 < H)
    (ht₀ : t₀ ∈ Ioo (4 : ℝ) 5) :
    windingNumber (thetaBoundary B H) 0 6 (thetaBoundary B H t₀) = 1 / 2 := by
  rw [windingNumber_eq_of_hasCauchyPVAt
    (hasCauchyPVAt_thetaBoundary_unitArc hB hBH hH ht₀)]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- Point-valued form of `windingNumber_thetaBoundary_unitArc`. -/
theorem windingNumber_thetaBoundary_unitArc_of_eq {B H t₀ : ℝ} {w : ℂ}
    (hB : 1 / 2 < B) (hBH : B⁻¹ < H) (hH : 1 < H)
    (ht₀ : t₀ ∈ Ioo (4 : ℝ) 5) (hw : thetaBoundary B H t₀ = w) :
    windingNumber (thetaBoundary B H) 0 6 w = 1 / 2 := by
  rw [← hw]
  exact windingNumber_thetaBoundary_unitArc hB hBH hH ht₀

/-- A unit-circle point above the cusp cutoff lies on the active arc, hence has weight `1/2`. -/
theorem windingNumber_thetaBoundary_eq_half_of_norm_eq_one {B H : ℝ} {w : ℂ}
    (hB : 1 / 2 < B) (hBH : B⁻¹ < H) (hH : 1 < H)
    (hnorm : ‖w‖ = 1) (hbottom : B⁻¹ < w.im) :
    windingNumber (thetaBoundary B H) 0 6 w = 1 / 2 := by
  have hBpos : 0 < B := by linarith
  have hBinv : 0 < B⁻¹ := inv_pos.mpr hBpos
  have him : 0 < w.im := hBinv.trans hbottom
  have hw0 : w ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hnorm
    norm_num at hnorm
  have ha0 := thetaCuspCutAngle_pos hBpos
  have haHalf : thetaCuspCutAngle B < Real.pi / 2 := by
    linarith [two_mul_thetaCuspCutAngle_lt_pi hB]
  have hsinaLe : Real.sin (thetaCuspCutAngle B) ≤ B⁻¹ := by
    have hend := congrArg Complex.im (thetaPaperCusp_right_endpoint hBpos)
    have hcusp := thetaPaperCuspPoint_im_le_inv (B := B) (x := (1 / 2 : ℝ)) hBpos
    have hend' : (thetaPaperCuspPoint B (1 / 2)).im =
        Real.sin (thetaCuspCutAngle B) := by
      simpa [thetaPaperCuspPoint, rightUnitArcPoint,
        Complex.exp_ofReal_mul_I_im] using hend
    rwa [hend'] at hcusp
  have hsinarg : Real.sin (Complex.arg w) = w.im := by
    rw [Complex.sin_arg, hnorm, div_one]
  have hsine : Real.sin (thetaCuspCutAngle B) < Real.sin (Complex.arg w) := by
    rw [hsinarg]
    exact hsinaLe.trans_lt hbottom
  have hargNonneg : 0 ≤ Complex.arg w := Complex.arg_nonneg_iff.mpr him.le
  have hargPi : Complex.arg w < Real.pi :=
    Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')
  have hargLower : thetaCuspCutAngle B < Complex.arg w := by
    by_cases hmid : Complex.arg w < Real.pi / 2
    · by_contra hnot
      have hsinle : Real.sin (Complex.arg w) ≤
          Real.sin (thetaCuspCutAngle B) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos]) haHalf.le (le_of_not_gt hnot)
      linarith
    · exact haHalf.trans_le (le_of_not_gt hmid)
  have hargUpper : Complex.arg w < Real.pi - thetaCuspCutAngle B := by
    by_cases hmid : Complex.arg w ≤ Real.pi / 2
    · linarith
    · have hbeta0 : 0 < Real.pi - Complex.arg w := by linarith
      have hbetaHalf : Real.pi - Complex.arg w ≤ Real.pi / 2 := by
        linarith [not_le.mp hmid]
      have hsine' : Real.sin (thetaCuspCutAngle B) <
          Real.sin (Real.pi - Complex.arg w) := by
        rw [Real.sin_pi_sub]
        exact hsine
      have habeta : thetaCuspCutAngle B < Real.pi - Complex.arg w := by
        by_contra hnot
        have hsinle : Real.sin (Real.pi - Complex.arg w) ≤
            Real.sin (thetaCuspCutAngle B) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [Real.pi_pos]) haHalf.le (le_of_not_gt hnot)
        linarith
      linarith
  set t₀ : ℝ := 4 +
    ((Real.pi - thetaCuspCutAngle B) - Complex.arg w) / thetaArcSpeed B with ht₀Def
  have hp := thetaArcSpeed_pos hB
  have ht₀ : t₀ ∈ Ioo (4 : ℝ) 5 := by
    rw [ht₀Def]
    constructor
    · exact lt_add_of_pos_right 4 (div_pos (by linarith) hp)
    · have hquot :
          ((Real.pi - thetaCuspCutAngle B) - Complex.arg w) /
              thetaArcSpeed B < 1 := by
        rw [div_lt_one hp]
        unfold thetaArcSpeed
        linarith
      linarith
  have hangle : (Real.pi - thetaCuspCutAngle B) -
      (t₀ - 4) * thetaArcSpeed B = Complex.arg w := by
    rw [ht₀Def]
    field_simp [hp.ne']
    ring
  have hw : thetaBoundary B H t₀ = w := by
    rw [eqOn_thetaBoundarySegment5 B H hBpos ⟨ht₀.1.le, ht₀.2.le⟩,
      thetaBoundarySegment5_angle, hangle, circleMap, zero_add,
      Complex.ofReal_one, one_mul]
    have hpolar := Complex.norm_mul_exp_arg_mul_I w
    rw [hnorm, Complex.ofReal_one, one_mul] at hpolar
    exact hpolar
  exact windingNumber_thetaBoundary_unitArc_of_eq hB hBH hH ht₀ hw

@[simp]
theorem thetaBoundary_nine_halves {B H : ℝ} (hB : 0 < B) :
    thetaBoundary B H (9 / 2 : ℝ) = I := by
  rw [eqOn_thetaBoundarySegment5 B H hB (by norm_num), thetaBoundarySegment5_angle]
  have hangle : (Real.pi - thetaCuspCutAngle B) -
      ((9 / 2 : ℝ) - 4) * thetaArcSpeed B = Real.pi / 2 := by
    unfold thetaArcSpeed
    ring
  rw [hangle, circleMap, zero_add, Complex.ofReal_one, one_mul]
  rw [show ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 by norm_num]
  exact Complex.exp_pi_div_two_mul_I

/-- In particular, the elliptic point `i` has winding weight `1/2`. -/
@[simp]
theorem windingNumber_thetaBoundary_I {B H : ℝ}
    (hB : 1 / 2 < B) (hBH : B⁻¹ < H) (hH : 1 < H) :
    windingNumber (thetaBoundary B H) 0 6 I = 1 / 2 := by
  rw [← thetaBoundary_nine_halves (B := B) (H := H) (by linarith)]
  exact windingNumber_thetaBoundary_unitArc hB hBH hH (by norm_num)


end

end MeyerProblem.Appendix
