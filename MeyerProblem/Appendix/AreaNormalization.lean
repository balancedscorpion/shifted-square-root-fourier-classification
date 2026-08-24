import MeyerProblem.Appendix.ThetaFundamentalDomain

/-!
# Exact normalization of the theta fundamental-domain volume

This module closes the normalization gap between the invariant
`UpperHalfPlane.volume` and the real hyperbolic-area calculation.  It identifies the exact
vertical fibres away from the two measure-zero endpoints, evaluates their nonnegative
Lebesgue integrals, and proves that the invariant volume of the closed theta region is
`ENNReal.ofReal Real.pi`.
-/

namespace MeyerProblem.Appendix

noncomputable section

open Complex MeasureTheory Set
open scoped ENNReal UpperHalfPlane

/-- Above a horizontal coordinate strictly between `-1` and `1`, the closed theta region is
the vertical ray beginning at the unit semicircle. -/
theorem thetaFundamentalDomainVerticalFiber_eq_Ici {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    thetaFundamentalDomainVerticalFiber x = Ici (Real.sqrt (1 - x ^ 2)) := by
  ext y
  have hrad : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsqrt : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.2 hrad
  have hsqrtSq : (Real.sqrt (1 - x ^ 2)) ^ 2 = 1 - x ^ 2 := by
    rw [Real.sq_sqrt hrad.le]
  constructor
  · rintro ⟨hy, -, hnorm⟩
    have hnormSq : 1 ≤ x ^ 2 + y ^ 2 := by
      have h := Complex.one_le_normSq_iff.mpr hnorm
      simpa [Complex.normSq_apply, pow_two] using h
    have hy0 : 0 ≤ y := hy.le
    have hs0 : 0 ≤ Real.sqrt (1 - x ^ 2) := hsqrt.le
    apply (sq_le_sq₀ hs0 hy0).mp
    nlinarith
  · intro hy
    have hy0 : 0 < y := hsqrt.trans_le hy
    have habsx : |x| ≤ 1 := (abs_lt.mpr hx).le
    have hnormSq : 1 ≤ x ^ 2 + y ^ 2 := by
      have hs0 : 0 ≤ Real.sqrt (1 - x ^ 2) := hsqrt.le
      have hsq := (sq_le_sq₀ hs0 hy0.le).mpr hy
      nlinarith
    refine ⟨hy0, habsx, ?_⟩
    apply Complex.one_le_normSq_iff.mp
    simpa [Complex.normSq_apply, pow_two] using hnormSq

/-- On the positive half-line, the bundled nonnegative hyperbolic density is the `ENNReal`
embedding of the usual real power `y⁻²`. -/
theorem thetaHyperbolicDensity_eq_ofReal_rpow {x y : ℝ} (hy : 0 < y) :
    thetaHyperbolicDensity (x, y) = ENNReal.ofReal (y ^ (-2 : ℝ)) := by
  let q : NNReal := ⟨y, hy.le⟩
  have hnn : ‖y‖₊ = q := by
    apply NNReal.eq
    change ‖y‖ = y
    exact Real.norm_of_nonneg hy.le
  have hyNN : q ≠ 0 := by
    intro h
    have h' := congrArg (fun q : NNReal ↦ (q : ℝ)) h
    simpa [q] using hy.ne' h'
  rw [thetaHyperbolicDensity, hnn]
  rw [Real.rpow_neg hy.le, Real.rpow_two]
  rw [ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hy), ENNReal.ofReal_pow hy.le]
  rw [ENNReal.ofReal_eq_coe_nnreal hy.le]
  change (↑(1 / q) : ℝ≥0∞) ^ 2 = ((↑q : ℝ≥0∞) ^ 2)⁻¹
  rw [show (1 / q : NNReal) = q⁻¹ by simp [div_eq_mul_inv]]
  rw [ENNReal.coe_inv hyNN]
  exact (ENNReal.inv_pow (a := (↑q : ℝ≥0∞)) (n := 2)).symm

/-- The nonnegative vertical integral over an interior horizontal coordinate is the reciprocal
height of the unit semicircle. -/
theorem lintegral_thetaHyperbolicDensity_verticalFiber {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (∫⁻ y : ℝ in thetaFundamentalDomainVerticalFiber x,
        thetaHyperbolicDensity (x, y)) =
      ENNReal.ofReal (Real.sqrt (1 - x ^ 2))⁻¹ := by
  let a : ℝ := Real.sqrt (1 - x ^ 2)
  have hrad : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have ha : 0 < a := Real.sqrt_pos.2 hrad
  rw [thetaFundamentalDomainVerticalFiber_eq_Ici hx]
  change (∫⁻ y : ℝ in Ici a, thetaHyperbolicDensity (x, y)) = ENNReal.ofReal a⁻¹
  rw [setLIntegral_congr_fun measurableSet_Ici (fun y hy ↦
    thetaHyperbolicDensity_eq_ofReal_rpow (ha.trans_le hy))]
  have hintIoi : IntegrableOn (fun y : ℝ ↦ y ^ (-2 : ℝ)) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) ha
  have hintIci : IntegrableOn (fun y : ℝ ↦ y ^ (-2 : ℝ)) (Ici a) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hintIoi
  have hnonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ici a)]
      (fun y : ℝ ↦ y ^ (-2 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    exact Real.rpow_nonneg (ha.le.trans hy) _
  rw [← ofReal_integral_eq_lintegral_ofReal hintIci hnonneg]
  congr 1
  rw [integral_Ici_eq_integral_Ioi]
  have h := integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) ha
  convert h using 1
  · norm_num [Real.rpow_neg_one]

/-- Outside the closed horizontal span of the theta region, the vertical fibre is empty. -/
theorem thetaFundamentalDomainVerticalFiber_eq_empty {x : ℝ}
    (hx : x < -1 ∨ 1 < x) :
    thetaFundamentalDomainVerticalFiber x = ∅ := by
  ext y
  constructor
  · rintro ⟨-, hbound, -⟩
    have hbounds := abs_le.mp hbound
    rcases hx with hx | hx <;> linarith
  · simp

/-- The literal iterated `ENNReal` integral obtained from invariant-volume transport equals the
outer nonnegative integral of the reciprocal semicircle height.  The two endpoint fibres may
have infinite vertical integral, but they form a null set and hence make no contribution. -/
theorem thetaFundamentalDomain_iterated_lintegral_eq_semicircle :
    (∫⁻ x : ℝ, ∫⁻ y : ℝ in thetaFundamentalDomainVerticalFiber x,
        thetaHyperbolicDensity (x, y)) =
      ∫⁻ x : ℝ in Ioo (-1 : ℝ) 1,
        ENNReal.ofReal (Real.sqrt (1 - x ^ 2))⁻¹ := by
  rw [← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr_ae
  have hendpoints :
      ∀ᵐ x : ℝ ∂(volume : Measure ℝ), x ∉ ({-1, 1} : Set ℝ) :=
    compl_mem_ae_iff.mpr (Set.Finite.measure_zero (by simp) volume)
  filter_upwards [hendpoints] with x hxendpoints
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hxendpoints
  by_cases hx : x ∈ Ioo (-1 : ℝ) 1
  · rw [indicator_of_mem hx]
    exact lintegral_thetaHyperbolicDensity_verticalFiber hx
  · rw [indicator_of_notMem hx]
    have hout : x < -1 ∨ 1 < x := by
      have hx' : ¬ ((-1 : ℝ) < x ∧ x < 1) := by simpa only [mem_Ioo] using hx
      rcases not_and_or.mp hx' with hleft | hright
      · exact Or.inl (lt_of_le_of_ne (le_of_not_gt hleft) hxendpoints.1)
      · exact Or.inr (lt_of_le_of_ne (le_of_not_gt hright) (Ne.symm hxendpoints.2))
    rw [thetaFundamentalDomainVerticalFiber_eq_empty hout]
    simp

/-- The outer nonnegative semicircle-height integral has the exact normalization `π`. -/
theorem lintegral_semicircle_inv_eq_ofReal_pi :
    (∫⁻ x : ℝ in Ioo (-1 : ℝ) 1,
        ENNReal.ofReal (Real.sqrt (1 - x ^ 2))⁻¹) =
      ENNReal.ofReal Real.pi := by
  let f : ℝ → ℝ := fun x ↦ (Real.sqrt (1 - x ^ 2))⁻¹
  have hint : IntegrableOn f (Ioo (-1 : ℝ) 1) := by
    simpa [f] using
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
        Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv
  have hnonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 1)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hreal : ∫ x : ℝ in Ioo (-1 : ℝ) 1, f x = Real.pi := by
    rw [← integral_Ioc_eq_integral_Ioo]
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact thetaFundamentalDomain_area_integral
  change (∫⁻ x : ℝ in Ioo (-1 : ℝ) 1, ENNReal.ofReal (f x)) =
    ENNReal.ofReal Real.pi
  calc
    (∫⁻ x : ℝ in Ioo (-1 : ℝ) 1, ENNReal.ofReal (f x)) =
        ENNReal.ofReal (∫ x : ℝ in Ioo (-1 : ℝ) 1, f x) :=
      (ofReal_integral_eq_lintegral_ofReal hint hnonneg).symm
    _ = ENNReal.ofReal Real.pi := congrArg ENNReal.ofReal hreal

/-- **Exact invariant-volume normalization.** The `UpperHalfPlane.volume` of the closed theta
fundamental region is exactly `π`, embedded in `ENNReal`. -/
theorem volume_thetaFundamentalDomain_eq_ofReal_pi :
    volume thetaFundamentalDomain = ENNReal.ofReal Real.pi := by
  rw [volume_thetaFundamentalDomain_eq_iterated_lintegral]
  rw [thetaFundamentalDomain_iterated_lintegral_eq_semicircle]
  exact lintegral_semicircle_inv_eq_ofReal_pi

end

end MeyerProblem.Appendix
