import MeyerProblem.Eta.RealPowers
import MeyerProblem.Eta.Transformations

/-!
# Exact eta-logarithm constants at the cusp `1 / 2`

The parabolic map `z ↦ z / (2 z + 1)` is written as two inversions separated by a translation.
Keeping the calculation at the level of the product-normalized logarithm fixes all phase constants,
including the non-unit modulus in the third identity.
-/

namespace MeyerProblem

noncomputable section

open Complex Function Set
open scoped Real

namespace Eta

/-- The principal logarithm restricted to the upper half-plane. -/
def LogH (z : UpperHalfPlane) : ℂ :=
  Complex.log (z : ℂ)

@[simp]
theorem exp_LogH (z : UpperHalfPlane) :
    Complex.exp (LogH z) = (z : ℂ) := by
  exact Complex.exp_log z.ne_zero

/-- Rotating the upper half-plane to the right half-plane compares the two selected logarithms
with the exact phase `-π i / 2`. -/
theorem LogR_neg_I_eq_LogH_sub (z : UpperHalfPlane) :
    LogR (-Complex.I * (z : ℂ)) =
      LogH z - (Real.pi : ℂ) * Complex.I / 2 := by
  rw [LogR_neg_I_mul]
  simp only [LogH, Complex.log_I]
  ring

/-- Exponentiated form of the `LogR`/`LogH` bridge, usable for every real exponent. -/
theorem exp_real_mul_LogR_neg_I (r : ℝ) (z : UpperHalfPlane) :
    Complex.exp ((r : ℂ) * LogR (-Complex.I * (z : ℂ))) =
      Complex.exp (-(r : ℂ) * ((Real.pi : ℂ) * Complex.I / 2)) *
        Complex.exp ((r : ℂ) * LogH z) := by
  rw [LogR_neg_I_eq_LogH_sub, mul_sub, Complex.exp_sub]
  rw [div_eq_mul_inv, ← Complex.exp_neg]
  ring_nf

/-- Invert, translate left by `m`, and stay in the upper half-plane. -/
def shiftedInversion (m : ℝ) (z : UpperHalfPlane) : UpperHalfPlane :=
  (-m) +ᵥ inversion z

@[simp]
theorem shiftedInversion_coe (m : ℝ) (z : UpperHalfPlane) :
    (shiftedInversion m z : ℂ) = -1 / (z : ℂ) - m := by
  simp [shiftedInversion, sub_eq_add_neg, add_comm]

/-- The upper-half-plane denominator `m z + 1`. -/
def cuspDenominator (m : ℝ) (hm : 0 < m) (z : UpperHalfPlane) : UpperHalfPlane :=
  ⟨(m : ℂ) * (z : ℂ) + 1, by
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, one_im]
    exact mul_pos hm z.im_pos⟩

@[simp]
theorem cuspDenominator_coe (m : ℝ) (hm : 0 < m) (z : UpperHalfPlane) :
    (cuspDenominator m hm z : ℂ) = (m : ℂ) * (z : ℂ) + 1 :=
  rfl

/-- The parabolic map obtained from `S T⁻ᵐ S`; on complex points it is
`z ↦ z / (m z + 1)`. -/
def cuspMap (m : ℝ) (z : UpperHalfPlane) : UpperHalfPlane :=
  inversion (shiftedInversion m z)

@[simp]
theorem cuspMap_coe (m : ℝ) (z : UpperHalfPlane) :
    (cuspMap m z : ℂ) = (z : ℂ) / ((m : ℂ) * (z : ℂ) + 1) := by
  simp only [cuspMap, inversion_coe, shiftedInversion_coe]
  field_simp [z.ne_zero, (shiftedInversion m z).ne_zero]
  change -(1 / (-1 - (z : ℂ) * m)) = 1 / ((z : ℂ) * m + 1)
  rw [show -1 - (z : ℂ) * m = -((z : ℂ) * m + 1) by ring,
    div_neg, neg_neg]

/-- The cusp-half parabolic map `z ↦ z / (2 z + 1)`. -/
def sigma (z : UpperHalfPlane) : UpperHalfPlane :=
  cuspMap 2 z

@[simp]
theorem sigma_coe (z : UpperHalfPlane) :
    (sigma z : ℂ) = (z : ℂ) / (2 * (z : ℂ) + 1) := by
  simp only [sigma, cuspMap_coe]
  congr 1

/-- The denominator `2 z + 1`, bundled with its upper-half-plane proof. -/
def cuspHalfDenominator (z : UpperHalfPlane) : UpperHalfPlane :=
  cuspDenominator 2 (by norm_num) z

@[simp]
theorem cuspHalfDenominator_coe (z : UpperHalfPlane) :
    (cuspHalfDenominator z : ℂ) = 2 * (z : ℂ) + 1 := by
  simp only [cuspHalfDenominator, cuspDenominator_coe]
  norm_num [mul_comm]

/-- The selected upper-half-plane logarithm of `2 z + 1`. -/
def cuspHalfLog (z : UpperHalfPlane) : ℂ :=
  LogH (cuspHalfDenominator z)

/-- Positive rescaling as a self-map of the upper half-plane. -/
def positiveScale (c : ℝ) (hc : 0 < c) (z : UpperHalfPlane) : UpperHalfPlane :=
  ⟨(c : ℂ) * (z : ℂ), by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos hc z.im_pos⟩

@[simp]
theorem positiveScale_coe (c : ℝ) (hc : 0 < c) (z : UpperHalfPlane) :
    (positiveScale c hc z : ℂ) = (c : ℂ) * (z : ℂ) :=
  rfl

/-- Translation by one half, needed for the `4 * sigma z` identity. -/
def halfTranslate (z : UpperHalfPlane) : UpperHalfPlane :=
  (1 / 2 : ℝ) +ᵥ z

@[simp]
theorem halfTranslate_coe (z : UpperHalfPlane) :
    (halfTranslate z : ℂ) = (z : ℂ) + 1 / 2 := by
  simp only [halfTranslate, UpperHalfPlane.coe_vadd]
  push_cast
  ring

/-- Subtracting one has the inverse logarithmic phase to translation by one. -/
theorem canonicalLog_sub_one (w : ℂ) :
    canonicalLog (w - 1) = canonicalLog w - (Real.pi : ℂ) * Complex.I / 12 := by
  have h := canonicalLog_add_one (w - 1)
  rw [sub_add_cancel] at h
  linear_combination -h

/-- Iterated negative integral translation for the canonical logarithm. -/
theorem canonicalLog_sub_nat (w : ℂ) (n : ℕ) :
    canonicalLog (w - n) =
      canonicalLog w - (n : ℂ) * ((Real.pi : ℂ) * Complex.I / 12) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show w - (n + 1 : ℕ) = (w - n) - 1 by
        push_cast
        ring]
      rw [canonicalLog_sub_one, ih]
      push_cast
      ring

/-- The two right-half-plane logarithms arising from the `S T⁻ᵐ S` decomposition add to the
selected upper-half-plane logarithm of `m z + 1`. -/
theorem LogR_add_shiftedInversion (m : ℝ) (hm : 0 < m) (z : UpperHalfPlane) :
    LogR (-Complex.I * (z : ℂ)) +
        LogR (-Complex.I * (shiftedInversion m z : ℂ)) =
      LogH (cuspDenominator m hm z) := by
  let f : ℂ → ℂ := fun w ↦
    LogR (-Complex.I * w) + LogR (-Complex.I * (-1 / w - (m : ℂ)))
  let g : ℂ → ℂ := fun w ↦ Complex.log ((m : ℂ) * w + 1)
  let U : Set ℂ := UpperHalfPlane.upperHalfPlaneSet
  have hfderiv (w : ℂ) (hw : w ∈ U) :
      HasDerivAt f ((m : ℂ) / ((m : ℂ) * w + 1)) w := by
    let u : UpperHalfPlane := ⟨w, hw⟩
    have hw0 : w ≠ 0 := u.ne_zero
    have hdIm : 0 < (((m : ℂ) * w + 1).im) := by
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, one_im]
      exact mul_pos hm hw
    have hd0 : (m : ℂ) * w + 1 ≠ 0 := by
      intro hzero
      rw [hzero] at hdIm
      simp at hdIm
    have hd0' : 1 + (m : ℂ) * w ≠ 0 := by
      simpa only [add_comm] using hd0
    have hA : -Complex.I * w ∈ rightHalfPlaneSet :=
      neg_I_mul_mem_rightHalfPlane u
    let v := shiftedInversion m u
    have hv0 : (-1 / w - (m : ℂ)) ≠ 0 := by
      simpa [v, shiftedInversion_coe] using v.ne_zero
    have hB : -Complex.I * (-1 / w - (m : ℂ)) ∈ rightHalfPlaneSet := by
      simpa [v, shiftedInversion_coe] using neg_I_mul_mem_rightHalfPlane v
    have hAinner : HasDerivAt (fun y : ℂ ↦ -Complex.I * y) (-Complex.I) w := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id w).const_mul (-Complex.I)
    have hAlog : HasDerivAt (fun y : ℂ ↦ LogR (-Complex.I * y))
        ((-Complex.I * w)⁻¹ * (-Complex.I)) w := by
      exact (Complex.hasDerivAt_log (rightHalfPlaneSet_subset_slitPlane hA)).comp w hAinner
    have hq : HasDerivAt (fun y : ℂ ↦ -1 / y - (m : ℂ)) (1 / w ^ 2) w := by
      simpa using
        (((hasDerivAt_const (x := w) (-1 : ℂ)).div (hasDerivAt_id w) hw0).sub_const
          (m : ℂ))
    have hBinner : HasDerivAt
        (fun y : ℂ ↦ -Complex.I * (-1 / y - (m : ℂ)))
        (-Complex.I * (1 / w ^ 2)) w :=
      hq.const_mul (-Complex.I)
    have hBlog : HasDerivAt
        (fun y : ℂ ↦ LogR (-Complex.I * (-1 / y - (m : ℂ))))
        ((-Complex.I * (-1 / w - (m : ℂ)))⁻¹ *
          (-Complex.I * (1 / w ^ 2))) w := by
      exact (Complex.hasDerivAt_log (rightHalfPlaneSet_subset_slitPlane hB)).comp w hBinner
    have hsum := hAlog.add hBlog
    change HasDerivAt f _ w at hsum ⊢
    convert hsum using 1
    field_simp [hw0, hv0, hd0]
    rw [show -1 - (m : ℂ) * w = -(1 + (m : ℂ) * w) by ring, div_neg]
    field_simp [hd0']
    ring
  have hgderiv (w : ℂ) (hw : w ∈ U) :
      HasDerivAt g ((m : ℂ) / ((m : ℂ) * w + 1)) w := by
    have hdIm : 0 < (((m : ℂ) * w + 1).im) := by
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, one_im]
      exact mul_pos hm hw
    have hdSlit : (m : ℂ) * w + 1 ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      exact Or.inr hdIm.ne'
    have hinner : HasDerivAt (fun y : ℂ ↦ (m : ℂ) * y + 1) (m : ℂ) w := by
      simpa only [id_eq, mul_one] using
        ((hasDerivAt_id w).const_mul (m : ℂ)).add_const 1
    have hlog := (Complex.hasDerivAt_log hdSlit).comp w hinner
    change HasDerivAt g _ w at hlog ⊢
    simpa only [div_eq_mul_inv, mul_comm] using hlog
  have hf : DifferentiableOn ℂ f U := fun w hw ↦ (hfderiv w hw).differentiableAt.differentiableWithinAt
  have hg : DifferentiableOn ℂ g U := fun w hw ↦ (hgderiv w hw).differentiableAt.differentiableWithinAt
  have hderiv : U.EqOn (deriv f) (deriv g) := by
    intro w hw
    rw [(hfderiv w hw).deriv, (hgderiv w hw).deriv]
  have hI : Complex.I ∈ U := by simp [U]
  have hbase : f Complex.I = g Complex.I := by
    dsimp [f, g, LogR]
    rw [show -Complex.I * Complex.I = 1 by simp, Complex.log_one, zero_add]
    congr 1
    field_simp
    ring
  have hfg : U.EqOn f g :=
    UpperHalfPlane.isOpen_upperHalfPlaneSet.eqOn_of_deriv_eq
      (Convex.isPreconnected (convex_halfSpace_im_gt 0)) hf hg hderiv hI hbase
  simpa only [f, g, U, shiftedInversion_coe, LogH, cuspDenominator_coe] using hfg z.im_pos

/-- Exact canonical-log transformation for `S T⁻ⁿ S`. -/
theorem canonicalLog_cuspMap_nat (n : ℕ) (hn : 0 < n) (z : UpperHalfPlane) :
    canonicalLog (cuspMap (n : ℝ) z : ℂ) =
      canonicalLog (z : ℂ) +
        (1 / 2 : ℂ) * LogH (cuspDenominator (n : ℝ) (by exact_mod_cast hn) z) -
        (n : ℂ) * ((Real.pi : ℂ) * Complex.I / 12) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hbridge := LogR_add_shiftedInversion (n : ℝ) hnR z
  calc
    canonicalLog (cuspMap (n : ℝ) z : ℂ) =
        canonicalLog (shiftedInversion (n : ℝ) z : ℂ) +
          (1 / 2 : ℂ) *
            LogR (-Complex.I * (shiftedInversion (n : ℝ) z : ℂ)) := by
              simpa only [cuspMap, inversion_coe] using
                canonicalLog_S (shiftedInversion (n : ℝ) z)
    _ = canonicalLog (z : ℂ) +
          (1 / 2 : ℂ) * LogR (-Complex.I * (z : ℂ)) -
          (n : ℂ) * ((Real.pi : ℂ) * Complex.I / 12) +
          (1 / 2 : ℂ) *
            LogR (-Complex.I * (shiftedInversion (n : ℝ) z : ℂ)) := by
      rw [shiftedInversion_coe]
      rw [show (((n : ℝ) : ℂ)) = (n : ℂ) by norm_cast]
      rw [canonicalLog_sub_nat, canonicalLog_S]
    _ = canonicalLog (z : ℂ) +
          (1 / 2 : ℂ) *
            (LogR (-Complex.I * (z : ℂ)) +
              LogR (-Complex.I * (shiftedInversion (n : ℝ) z : ℂ))) -
          (n : ℂ) * ((Real.pi : ℂ) * Complex.I / 12) := by ring
    _ = _ := by rw [hbridge]

/-- Additive logarithm of `C₁ = exp (-π i / 6)`. -/
def cuspLogConstant1 : ℂ :=
  -(Real.pi : ℂ) * Complex.I / 6

/-- Additive logarithm of `C₂ = exp (-π i / 12)`. -/
def cuspLogConstant2 : ℂ :=
  -(Real.pi : ℂ) * Complex.I / 12

/-- Additive logarithm of
`C₃ = exp (-log 2 / 2 - π i / 12)`. -/
def cuspLogConstant3 : ℂ :=
  -Complex.ofReal (Real.log 2) / 2 - (Real.pi : ℂ) * Complex.I / 12

/-- Selected multiplicative cusp constant `C₁`. -/
def cuspConstant1 : ℂ := Complex.exp cuspLogConstant1

/-- Selected multiplicative cusp constant `C₂`. -/
def cuspConstant2 : ℂ := Complex.exp cuspLogConstant2

/-- Selected multiplicative cusp constant `C₃`, whose modulus is `2⁻¹/²`. -/
def cuspConstant3 : ℂ := Complex.exp cuspLogConstant3

theorem cuspConstant1_eq :
    cuspConstant1 = Complex.exp (-(Real.pi : ℂ) * Complex.I / 6) :=
  rfl

theorem cuspConstant2_eq :
    cuspConstant2 = Complex.exp (-(Real.pi : ℂ) * Complex.I / 12) :=
  rfl

theorem cuspConstant3_eq :
    cuspConstant3 = Complex.exp
      (-(Real.log 2 : ℂ) / 2 - (Real.pi : ℂ) * Complex.I / 12) :=
  rfl

/-- The exact first cusp-half identity, including its additive phase. -/
theorem canonicalLog_sigma (z : UpperHalfPlane) :
    canonicalLog (sigma z : ℂ) =
      canonicalLog (z : ℂ) + (1 / 2 : ℂ) * cuspHalfLog z +
        cuspLogConstant1 := by
  have h := canonicalLog_cuspMap_nat 2 (by omega) z
  change canonicalLog (cuspMap 2 z : ℂ) =
    canonicalLog (z : ℂ) +
      (1 / 2 : ℂ) * LogH (cuspDenominator 2 (by norm_num) z) +
        cuspLogConstant1
  unfold cuspLogConstant1
  norm_num at h ⊢
  convert h using 1
  all_goals ring

/-- The exact identity at `2 * sigma z`; it compares with the eta logarithm at `2 z`. -/
theorem canonicalLog_two_mul_sigma (z : UpperHalfPlane) :
    canonicalLog (2 * (sigma z : ℂ)) =
      canonicalLog (2 * (z : ℂ)) + (1 / 2 : ℂ) * cuspHalfLog z +
        cuspLogConstant2 := by
  let z2 := positiveScale 2 (by norm_num) z
  have harg : 2 * (sigma z : ℂ) = (cuspMap 1 z2 : ℂ) := by
    simp only [sigma_coe, cuspMap_coe, z2, positiveScale_coe]
    norm_num
    rw [mul_div_assoc]
  rw [harg]
  have h := canonicalLog_cuspMap_nat 1 (by omega) z2
  have hden : cuspDenominator 1 (by norm_num) z2 = cuspHalfDenominator z := by
    apply UpperHalfPlane.ext
    simp only [cuspDenominator_coe, z2, positiveScale_coe, cuspHalfDenominator_coe]
    norm_num
  norm_num at h
  rw [hden] at h
  change canonicalLog (cuspMap 1 z2 : ℂ) =
    canonicalLog (2 * (z : ℂ)) +
      (1 / 2 : ℂ) * LogH (cuspHalfDenominator z) + cuspLogConstant2
  unfold cuspLogConstant2
  norm_num [z2] at h ⊢
  convert h using 1
  all_goals ring

/-- The right-half logarithm in the third identity, with its positive rescaling and phase made
explicit. -/
theorem LogR_neg_I_halfTranslate (z : UpperHalfPlane) :
    LogR (-Complex.I * (halfTranslate z : ℂ)) =
      cuspHalfLog z - (Real.log 2 : ℂ) -
        (Real.pi : ℂ) * Complex.I / 2 := by
  let d := cuspHalfDenominator z
  have hdR : -Complex.I * (d : ℂ) ∈ rightHalfPlaneSet :=
    neg_I_mul_mem_rightHalfPlane d
  have hscale := LogR_pos_mul (c := (1 / 2 : ℝ)) (by norm_num) hdR
  have harg :
      ((1 / 2 : ℝ) : ℂ) * (-Complex.I * (d : ℂ)) =
        -Complex.I * (halfTranslate z : ℂ) := by
    simp only [d, cuspHalfDenominator_coe, halfTranslate_coe]
    push_cast
    ring
  rw [harg] at hscale
  have hdbridge := LogR_neg_I_eq_LogH_sub d
  rw [hdbridge] at hscale
  have hlogHalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  rw [hlogHalf] at hscale
  dsimp only [d, cuspHalfLog] at hscale ⊢
  push_cast at hscale ⊢
  linear_combination hscale

/-- The exact identity at `4 * sigma z`; its comparison point is `z + 1/2`, and the resulting
constant has modulus `1 / √2`. -/
theorem canonicalLog_four_mul_sigma (z : UpperHalfPlane) :
    canonicalLog (4 * (sigma z : ℂ)) =
      canonicalLog (halfTranslate z : ℂ) +
        (1 / 2 : ℂ) * cuspHalfLog z + cuspLogConstant3 := by
  have harg :
      4 * (sigma z : ℂ) = (inversion (halfTranslate z) : ℂ) + 2 := by
    have hd0 : 2 * (z : ℂ) + 1 ≠ 0 := by
      have h := (cuspHalfDenominator z).ne_zero
      simpa only [cuspHalfDenominator_coe] using h
    have hd0' : 1 + (z : ℂ) * 2 ≠ 0 := by
      simpa only [add_comm, mul_comm] using hd0
    simp only [sigma_coe, inversion_coe, halfTranslate_coe]
    rw [show (z : ℂ) + 1 / 2 = (2 * (z : ℂ) + 1) / 2 by ring]
    field_simp [hd0, hd0']
    calc
      _ = (z : ℂ) * (1 + (z : ℂ) * 2)⁻¹ * 4 := by ring
      _ =
          (2 * (1 + (z : ℂ) * 2) - 2) * (1 + (z : ℂ) * 2)⁻¹ := by ring
      _ = 2 * ((1 + (z : ℂ) * 2) * (1 + (z : ℂ) * 2)⁻¹) -
          2 * (1 + (z : ℂ) * 2)⁻¹ := by ring
      _ = 2 - (1 + (z : ℂ) * 2)⁻¹ * 2 := by
        rw [mul_inv_cancel₀ hd0']
        ring
      _ = _ := by ring
  rw [harg]
  rw [show (inversion (halfTranslate z) : ℂ) + 2 =
      ((inversion (halfTranslate z) : ℂ) + 1) + 1 by ring]
  rw [canonicalLog_add_one, canonicalLog_add_one]
  rw [show (inversion (halfTranslate z) : ℂ) =
      -1 / (halfTranslate z : ℂ) by rfl]
  rw [canonicalLog_S, LogR_neg_I_halfTranslate]
  simp only [cuspLogConstant3]
  ring

/-- Exact real norm of the third constant. -/
theorem norm_cuspConstant3 :
    ‖cuspConstant3‖ = 1 / Real.sqrt 2 := by
  rw [cuspConstant3, Complex.norm_exp]
  have hre : cuspLogConstant3.re = -Real.log 2 / 2 := by
    simp only [cuspLogConstant3, Complex.sub_re, Complex.div_ofNat_re,
      Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im]
    ring
  rw [hre]
  rw [show -Real.log 2 / 2 = -(Real.log 2 / 2) by ring,
    Real.exp_neg, Real.exp_half, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  simp only [one_div]

end Eta

end


end MeyerProblem
