import MeyerProblem.Appendix.AnalyticFactorization
import MeyerProblem.Appendix.GlobalDivisor

/-!
# The paired unit-circle boundary

This module logarithmically differentiates theta inversion and integrates the two identified
halves of the unit-circle boundary together.  Boundary zeros form a finite null set, so the
paired formula is a genuine Lebesgue integral rather than a principal-value convention.
-/

namespace MeyerProblem.Appendix

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Interval UpperHalfPlane

/-- Logarithmic differentiation of the theta inversion law. -/
theorem logDeriv_thetaComplexRescaledFun_inversion
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hepsilon : epsilon ≠ 0)
    (z : UpperHalfPlane) (hz : thetaRescaledFun f z ≠ 0) :
    logDeriv (thetaComplexRescaledFun f) (thetaInversion z : ℂ) *
        ((z : ℂ) ^ 2)⁻¹ =
      logDeriv (thetaComplexRescaledFun f) (z : ℂ) +
        (kappa : ℂ) * (z : ℂ)⁻¹ := by
  let s : ℂ → ℂ := fun w ↦ -w⁻¹
  let a : ℂ → ℂ := fun w ↦
    epsilon * rightHalfPower (-Complex.I * w) kappa
  have hsDiff : DifferentiableAt ℂ s (z : ℂ) := by
    dsimp only [s]
    fun_prop (disch := exact z.ne_zero)
  have hsDeriv : deriv s (z : ℂ) = ((z : ℂ) ^ 2)⁻¹ := by
    simp [s, deriv_inv, pow_two]
  have haDiff : DifferentiableAt ℂ a (z : ℂ) := by
    have hright : -Complex.I * (z : ℂ) ∈ rightHalfPlaneSet :=
      thetaInversionArgument_mem z
    have hopen : IsOpen rightHalfPlaneSet :=
      isOpen_lt continuous_const Complex.continuous_re
    have hpow : DifferentiableAt ℂ (fun w : ℂ ↦ rightHalfPower w kappa)
        (-Complex.I * (z : ℂ)) :=
      (differentiableOn_rightHalfPower kappa _ hright).differentiableAt
        (hopen.mem_nhds hright)
    dsimp only [a]
    exact (differentiableAt_const (c := epsilon)).mul
      (hpow.comp (z : ℂ) (by fun_prop))
  have haNe : a (z : ℂ) ≠ 0 :=
    mul_ne_zero hepsilon
      (rightHalfPower_ne_zero (thetaInversionArgument_mem z) kappa)
  have hHdiff : DifferentiableAt ℂ (thetaComplexRescaledFun f) (z : ℂ) :=
    (analyticOnNhd_thetaComplexRescaledFun f (z : ℂ) z.im_pos).differentiableAt
  have hHsDiff : DifferentiableAt ℂ (thetaComplexRescaledFun f)
      (thetaInversion z : ℂ) :=
    (analyticOnNhd_thetaComplexRescaledFun f
      (thetaInversion z : ℂ) (thetaInversion z).im_pos).differentiableAt
  have hlocal :
      (thetaComplexRescaledFun f ∘ s) =ᶠ[nhds (z : ℂ)]
        (fun w ↦ a w * thetaComplexRescaledFun f w) := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    let uw : UpperHalfPlane := ⟨w, hw⟩
    have h := thetaRescaledFun_inversion f uw
    change thetaComplexRescaledFun f (-w⁻¹) =
      epsilon * rightHalfPower (-Complex.I * w) kappa *
        thetaComplexRescaledFun f w
    have hwcoe : w = (uw : ℂ) := rfl
    rw [hwcoe]
    rw [show -(uw : ℂ)⁻¹ = (thetaInversion uw : ℂ) by rfl]
    simpa only [thetaComplexRescaledFun_coe] using h
  have hlog := (logDeriv_congr_nhds hlocal).self_of_nhds
  have hsz : s (z : ℂ) = (thetaInversion z : ℂ) := rfl
  have hHszNe : thetaComplexRescaledFun f (s (z : ℂ)) ≠ 0 := by
    rw [hsz, thetaComplexRescaledFun_coe]
    rw [thetaRescaledFun_inversion]
    exact mul_ne_zero (mul_ne_zero hepsilon
      (rightHalfPower_ne_zero (thetaInversionArgument_mem z) kappa)) hz
  rw [logDeriv_comp (x := (z : ℂ)) hHsDiff hsDiff] at hlog
  have hmul := logDeriv_mul (f := a) (g := thetaComplexRescaledFun f)
    (z : ℂ) haNe hz haDiff hHdiff
  change logDeriv (fun w : ℂ ↦ a w * thetaComplexRescaledFun f w) (z : ℂ) = _ at hmul
  rw [hmul] at hlog
  rw [hsz, hsDeriv] at hlog
  have haLog : logDeriv a (z : ℂ) = (kappa : ℂ) * (z : ℂ)⁻¹ := by
    dsimp only [a]
    rw [logDeriv_const_mul (z : ℂ) epsilon hepsilon]
    let b : ℂ → ℂ := fun w ↦ (kappa : ℂ) * Complex.log (-Complex.I * w)
    have hinner : HasDerivAt (fun w : ℂ ↦ -Complex.I * w) (-Complex.I) (z : ℂ) := by
      simpa only [Function.id_def, mul_one] using
        (hasDerivAt_id (z : ℂ)).const_mul (-Complex.I)
    have hlog : HasDerivAt (fun w : ℂ ↦ Complex.log (-Complex.I * w))
        ((-Complex.I * (z : ℂ))⁻¹ * (-Complex.I)) (z : ℂ) :=
      (Complex.hasDerivAt_log (rightHalfPlaneSet_subset_slitPlane
        (thetaInversionArgument_mem z))).comp (z : ℂ) hinner
    have hb : HasDerivAt b
        ((kappa : ℂ) * (((-Complex.I * (z : ℂ))⁻¹ * (-Complex.I))))
        (z : ℂ) :=
      by simpa only [b] using hlog.const_mul (kappa : ℂ)
    have hexp : HasDerivAt (fun w ↦ Complex.exp (b w))
        (Complex.exp (b (z : ℂ)) *
          ((kappa : ℂ) * (((-Complex.I * (z : ℂ))⁻¹ * (-Complex.I)))))
        (z : ℂ) := (Complex.hasDerivAt_exp (b (z : ℂ))).comp (z : ℂ) hb
    change logDeriv (fun w ↦ Complex.exp (b w)) (z : ℂ) = _
    rw [logDeriv_apply, hexp.deriv]
    field_simp [Complex.exp_ne_zero, z.ne_zero, Complex.I_ne_zero]
  rw [haLog] at hlog
  simpa [add_comm] using hlog

/-- The two oppositely oriented halves of the unit semicircle have constant paired
logarithmic-derivative density. -/
theorem paired_unitArc_logDeriv_density
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hepsilon : epsilon ≠ 0)
    (z : UpperHalfPlane) (hz : thetaRescaledFun f z ≠ 0) :
    logDeriv (thetaComplexRescaledFun f) (thetaInversion z : ℂ) *
          (Complex.I * (z : ℂ)⁻¹) -
        logDeriv (thetaComplexRescaledFun f) (z : ℂ) *
          (Complex.I * (z : ℂ)) =
      Complex.I * (kappa : ℂ) := by
  have h := logDeriv_thetaComplexRescaledFun_inversion
    f hepsilon z hz
  have h' := congrArg (fun w : ℂ ↦ w * (Complex.I * (z : ℂ))) h
  field_simp [z.ne_zero] at h' ⊢
  linear_combination h'

/-- The right-half unit-circle parametrization. -/
def rightUnitArcPoint (t : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * Complex.I)

/-- The paired principal-value density on the two halves of the unit arc. -/
def thetaUnitArcPairedDensity
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (t : ℝ) : ℂ :=
  let z := rightUnitArcPoint t
  logDeriv (thetaComplexRescaledFun f) (-z⁻¹) * (Complex.I * z⁻¹) -
    logDeriv (thetaComplexRescaledFun f) z * (Complex.I * z)

/-- On every subinterval of the right half-arc, the paired logarithmic-derivative density
integrates to its constant value.  Possible boundary zeros occupy a finite null set. -/
theorem integral_thetaUnitArcPairedDensity_interval
    {kappa theta delta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi / 2) :
    (∫ t : ℝ in a..b, thetaUnitArcPairedDensity f t) =
      ((b - a : ℝ) : ℂ) * Complex.I * (kappa : ℂ) := by
  let arc : ℝ → ℂ := rightUnitArcPoint
  let Z : Set ℂ := thetaClosedInteriorZeroSet f
  let B : Set ℝ := {t | t ∈ Icc a b ∧ arc t ∈ Z}
  have hZfinite : Z.Finite :=
    finite_thetaClosedInteriorZeroSet f hf delta hkappa htheta hphase
  have hBfinite : B.Finite := by
    apply Set.Finite.of_finite_image (f := arc)
    · exact hZfinite.subset (by
        rintro _ ⟨t, ht, rfl⟩
        exact ht.2)
    · intro x hx y hy hxy
      have hxI : x ∈ Icc 0 Real.pi := by
        exact ⟨ha.trans hx.1.1, hx.1.2.trans hb |>.trans (by linarith [Real.pi_pos])⟩
      have hyI : y ∈ Icc 0 Real.pi := by
        exact ⟨ha.trans hy.1.1, hy.1.2.trans hb |>.trans (by linarith [Real.pi_pos])⟩
      apply Real.strictAntiOn_cos.injOn hxI hyI
      have hre := congrArg Complex.re hxy
      simpa [arc, rightUnitArcPoint, Complex.exp_ofReal_mul_I_re] using hre
  have hnull : volume (B ∪ {0, Real.pi / 2}) = 0 :=
    (hBfinite.union ((Set.finite_singleton (Real.pi / 2)).insert 0)).measure_zero volume
  calc
    (∫ t : ℝ in a..b, thetaUnitArcPairedDensity f t) =
        ∫ _t : ℝ in a..b, Complex.I * (kappa : ℂ) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr hnull] with t ht htu
      rw [Set.uIoc_of_le hab] at htu
      have ht0 : t ≠ 0 := by
        intro h
        exact ht (Or.inr (by simp [h]))
      have htpi : t ≠ Real.pi / 2 := by
        intro h
        exact ht (Or.inr (by simp [h]))
      have htpos : 0 < t := lt_of_le_of_lt ha htu.1
      have htlt : t < Real.pi / 2 := lt_of_le_of_ne (htu.2.trans hb) htpi
      have htsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi htpos
        (htlt.trans (by linarith [Real.pi_pos]))
      let z : UpperHalfPlane :=
        ⟨arc t, by simpa [arc, rightUnitArcPoint,
          Complex.exp_ofReal_mul_I_im] using htsin⟩
      have hzcoe : (z : ℂ) = arc t := rfl
      have hzmem : (arc t) ∈ thetaClosedInteriorZeroSet f → t ∈ B := by
        intro hz
        exact ⟨⟨htu.1.le, htu.2⟩, hz⟩
      have hzne : thetaRescaledFun f z ≠ 0 := by
        intro hzero
        apply ht
        exact Or.inl (hzmem (by
          have him : 0 < (arc t).im := by
            simpa [arc, rightUnitArcPoint,
              Complex.exp_ofReal_mul_I_im] using htsin
          have hcosnonneg : 0 ≤ Real.cos t :=
            Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], htlt.le⟩
          have hreNonneg : 0 ≤ (arc t).re := by
            simpa [arc, rightUnitArcPoint,
              Complex.exp_ofReal_mul_I_re] using hcosnonneg
          have hre : |(arc t).re| ≤ 1 := by
            rw [abs_of_nonneg hreNonneg]
            simpa [arc, rightUnitArcPoint,
              Complex.exp_ofReal_mul_I_re] using Real.cos_le_one t
          have hnorm : 1 ≤ ‖arc t‖ := by
            simp [arc, rightUnitArcPoint]
          have hfun : thetaComplexRescaledFun f (arc t) = 0 := by
            rw [← hzcoe, thetaComplexRescaledFun_coe]
            exact hzero
          exact ⟨him, hre, hnorm, hfun⟩))
      have hpair := paired_unitArc_logDeriv_density f
        (hphase.symm ▸ Complex.exp_ne_zero _) z hzne
      change thetaUnitArcPairedDensity f t = _
      dsimp only [thetaUnitArcPairedDensity]
      rw [show rightUnitArcPoint t = (z : ℂ) by rfl]
      change logDeriv (thetaComplexRescaledFun f) (-(z : ℂ)⁻¹) *
          (Complex.I * (z : ℂ)⁻¹) -
        logDeriv (thetaComplexRescaledFun f) (z : ℂ) *
          (Complex.I * (z : ℂ)) = _ at hpair
      exact hpair
    _ = ((b - a : ℝ) : ℂ) * Complex.I * (kappa : ℂ) := by
      rw [intervalIntegral.integral_const]
      rw [Complex.real_smul]
      push_cast
      ring

/-- After pairing the two `S`-identified halves, the full unit-arc logarithmic-derivative
integral is exactly `pi*i*kappa/2`. -/
theorem integral_thetaUnitArcPairedDensity
    {kappa theta delta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    (∫ t : ℝ in 0..Real.pi / 2, thetaUnitArcPairedDensity f t) =
      (Real.pi : ℂ) * Complex.I * (kappa : ℂ) / 2 := by
  rw [integral_thetaUnitArcPairedDensity_interval f hf hkappa htheta hphase
    (a := 0) (b := Real.pi / 2) (by positivity) (by positivity) le_rfl]
  push_cast
  ring

end

end MeyerProblem.Appendix
