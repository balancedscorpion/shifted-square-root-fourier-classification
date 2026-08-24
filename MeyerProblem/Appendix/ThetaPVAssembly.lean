import MeyerProblem.Appendix.ThetaBoundary
import TauCeti.Analysis.Contour.Cauchy.PrincipalValue.Concat
import TauCeti.Analysis.Contour.Crossing.Finiteness
import TauCeti.Analysis.Contour.Curve.ExcisedIntegrability
import TauCeti.Analysis.Contour.Curve.ExcisionMeasure
import TauCeti.Analysis.Contour.LogDerivFTC

/-!
# Principal-value assembly on the theta boundary

This file evaluates the logarithmic-derivative principal value on the six-piece truncated theta
boundary.  The excision is spatial (Tau Ceti's `HasCauchyPVWith`), so the same radius is used on
the two translated vertical sides and on the two inversion-paired halves of the unit arc.
-/

namespace MeyerProblem.Appendix

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Interval Real

private theorem deriv_thetaBoundarySegment1 (B H t : ℝ) :
    deriv (thetaBoundarySegment1 B H) t = (H - B⁻¹ : ℝ) * Complex.I := by
  have h : HasDerivAt
      (AffineMap.lineMap (1 + B⁻¹ * Complex.I) (1 + H * Complex.I))
      ((1 + H * Complex.I) - (1 + B⁻¹ * Complex.I)) t :=
    AffineMap.hasDerivAt_lineMap
  rw [show thetaBoundarySegment1 B H =
      AffineMap.lineMap (1 + B⁻¹ * Complex.I) (1 + H * Complex.I) by rfl, h.deriv]
  push_cast
  ring

private theorem deriv_thetaBoundarySegment2 (H t : ℝ) :
    deriv (thetaBoundarySegment2 H) t = -2 := by
  have hline : HasDerivAt
      (AffineMap.lineMap (1 + H * Complex.I) (-1 + H * Complex.I))
      ((-1 + H * Complex.I) - (1 + H * Complex.I)) (t - 1) :=
    AffineMap.hasDerivAt_lineMap
  have hsub : HasDerivAt (fun s : ℝ => s - 1) 1 t := (hasDerivAt_id t).sub_const 1
  have h := hline.scomp t hsub
  have hd := h.deriv
  change deriv (thetaBoundarySegment2 H) t =
    (1 : ℝ) • ((-1 + H * Complex.I) - (1 + H * Complex.I)) at hd
  rw [hd]
  norm_num

private theorem deriv_thetaBoundarySegment3 (B H t : ℝ) :
    deriv (thetaBoundarySegment3 B H) t = (B⁻¹ - H : ℝ) * Complex.I := by
  have hline : HasDerivAt
      (AffineMap.lineMap (-1 + H * Complex.I) (-1 + B⁻¹ * Complex.I))
      ((-1 + B⁻¹ * Complex.I) - (-1 + H * Complex.I)) (t - 2) :=
    AffineMap.hasDerivAt_lineMap
  have hsub : HasDerivAt (fun s : ℝ => s - 2) 1 t := (hasDerivAt_id t).sub_const 2
  have h := hline.scomp t hsub
  have hd := h.deriv
  change deriv (thetaBoundarySegment3 B H) t =
    (1 : ℝ) • ((-1 + B⁻¹ * Complex.I) - (-1 + H * Complex.I)) at hd
  rw [hd]
  simp only [one_smul]
  push_cast
  ring

private theorem thetaBoundarySegment1_three_sub (B H t : ℝ) :
    thetaBoundarySegment1 B H (3 - t) = thetaBoundarySegment3 B H t + 2 := by
  simp [thetaBoundarySegment1, thetaBoundarySegment3, AffineMap.lineMap_apply_module]
  push_cast
  ring

private theorem thetaBoundarySegment2_apply (H t : ℝ) :
    thetaBoundarySegment2 H t = ((3 - 2 * t : ℝ) : ℂ) + (H : ℂ) * Complex.I := by
  simp [thetaBoundarySegment2, AffineMap.lineMap_apply_module]
  push_cast
  ring

/-! ## The ceiling -/

/-- On every sufficiently high width-two horizontal, the raw theta logarithmic derivative has
integral `2πi` times the genuine (fractional plus integral) order at infinity. -/
theorem exists_curveIntegral_thetaInfinityHorizontal_eq_infinityOrder
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) :
    ∃ R > 0, ∃ A : ℝ, ∀ H, 0 < H → A ≤ H → thetaInfinityQRadius H ≤ R →
      (∫ᶜ z in thetaInfinityHorizontalPath H,
        logarithmicDerivativeForm (thetaComplexRescaledFun f) z) =
        2 * Real.pi * Complex.I * (thetaInfinityOrder f hf : ℂ) := by
  obtain ⟨R, hR, hfactor⟩ :=
    exists_curveIntegral_thetaInfinityCuspFunction_horizontal_eq_firstNonzeroIndex f hf
  obtain ⟨A, hA⟩ := exists_im_ge_thetaInfinityPeriodicPart_ne_zero f hf
  refine ⟨R, hR, A, fun H hH hAH hHR ↦ ?_⟩
  let C : ℂ → ℂ :=
    UpperHalfPlane.cuspFunction 2 (thetaInfinityPeriodicPart f) ∘
      Function.Periodic.qParam 2
  have hfactorEq := hfactor H hH hHR
  rw [thetaInfinityHorizontalPath, curveIntegral_segment] at hfactorEq ⊢
  let a : ℂ := (H : ℂ) * Complex.I
  let b : ℂ := 2 + (H : ℂ) * Complex.I
  have hlineIm : ∀ t ∈ Icc (0 : ℝ) 1,
      (AffineMap.lineMap a b t).im = H := by
    intro t _
    dsimp only [a, b]
    rw [AffineMap.lineMap_apply_module]
    simp
    ring
  have hCne : ∀ t ∈ Icc (0 : ℝ) 1,
      C (AffineMap.lineMap a b t) ≠ 0 := by
    intro t ht
    have hzIm : 0 < (AffineMap.lineMap a b t).im := by rw [hlineIm t ht]; exact hH
    let z : UpperHalfPlane := ⟨AffineMap.lineMap a b t, hzIm⟩
    have hpne : thetaInfinityPeriodicPart f z ≠ 0 := hA z (by simpa [z, hlineIm t ht])
    have hcusp : UpperHalfPlane.cuspFunction 2 (thetaInfinityPeriodicPart f)
        (Function.Periodic.qParam 2 (z : ℂ)) = thetaInfinityPeriodicPart f z := by
      simpa using UpperHalfPlane.eq_cuspFunction (h := (2 : ℝ)) z (by norm_num)
        (thetaInfinityPeriodicPart_periodic f)
    simpa only [C, Function.comp_apply, z] using hcusp.symm ▸ hpne
  have hCint : IntervalIntegrable
      (fun t : ℝ ↦ logDeriv C (AffineMap.lineMap a b t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hzIm : 0 < (AffineMap.lineMap a b t).im := by
      rw [hlineIm t ht]
      exact hH
    have hqmem : Function.Periodic.qParam 2 (AffineMap.lineMap a b t) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      exact Function.Periodic.norm_qParam_lt_one (by norm_num) hzIm
    have hCanalytic : AnalyticAt ℂ C (AffineMap.lineMap a b t) := by
      have hAanalytic : AnalyticAt ℂ
          (UpperHalfPlane.cuspFunction 2 (thetaInfinityPeriodicPart f))
          (Function.Periodic.qParam 2 (AffineMap.lineMap a b t)) :=
        (UpperHalfPlane.differentiableOn_cuspFunction_ball (h := (2 : ℝ))
        (by norm_num) (thetaInfinityPeriodicPart_periodic f)
        (mdifferentiable_thetaInfinityPeriodicPart f)
        (isBoundedAtImInfty_thetaInfinityPeriodicPart f)).analyticAt
          (isOpen_ball.mem_nhds hqmem)
      exact hAanalytic.comp (by
        unfold Function.Periodic.qParam
        fun_prop)
    have hlog : AnalyticAt ℂ (logDeriv C) (AffineMap.lineMap a b t) :=
      TauCeti.Contour.analyticAt_logDeriv_of_analyticAt hCanalytic (hCne t ht)
    exact hlog.continuousAt.comp_continuousWithinAt (by fun_prop)
  have hraw : ∀ t ∈ Icc (0 : ℝ) 1,
      logDeriv (thetaComplexRescaledFun f) (AffineMap.lineMap a b t) =
        (Real.pi : ℂ) * Complex.I * theta +
          logDeriv C (AffineMap.lineMap a b t) := by
    intro t ht
    apply logDeriv_thetaComplexRescaledFun_eq_infinityCuspFunction f
    · rw [hlineIm t ht]
      exact hH
    · exact hCne t ht
  have hfactorEq' :
      (∫ t : ℝ in 0..1, logDeriv C (AffineMap.lineMap a b t) * (b - a)) =
        2 * Real.pi * Complex.I * (firstNonzeroIndex f hf : ℂ) := by
    simpa only [a, b, C, logarithmicDerivativeForm_apply] using hfactorEq
  calc
    (∫ t : ℝ in 0..1,
        logarithmicDerivativeForm (thetaComplexRescaledFun f)
          (AffineMap.lineMap ((H : ℂ) * Complex.I)
            (2 + (H : ℂ) * Complex.I) t)
          ((2 + (H : ℂ) * Complex.I) - (H : ℂ) * Complex.I)) =
        ∫ t : ℝ in 0..1,
          ((Real.pi : ℂ) * Complex.I * theta +
            logDeriv C (AffineMap.lineMap a b t)) * (b - a) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      simpa only [a, b, logarithmicDerivativeForm_apply] using
        congrArg (fun w : ℂ ↦ w * (b - a)) (hraw t ht)
    _ = ((∫ _t : ℝ in 0..1, (Real.pi : ℂ) * Complex.I * theta * (b - a)) +
          ∫ t : ℝ in 0..1, logDeriv C (AffineMap.lineMap a b t) * (b - a)) := by
      rw [← intervalIntegral.integral_add]
      · apply intervalIntegral.integral_congr
        intro t _
        ring
      · exact intervalIntegrable_const
      · exact hCint.mul_const _
    _ = 2 * Real.pi * Complex.I * (thetaInfinityOrder f hf : ℂ) := by
      rw [intervalIntegral.integral_const, hfactorEq']
      norm_num
      unfold thetaInfinityOrder
      push_cast
      dsimp only [a, b]
      ring

/-- The ceiling is traversed from right to left, so its contribution is the negative of the
width-two infinity order. -/
theorem exists_intervalIntegral_thetaBoundarySegment2_eq_neg_infinityOrder
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) :
    ∃ R > 0, ∃ A : ℝ, ∀ H, 0 < H → A ≤ H → thetaInfinityQRadius H ≤ R →
      (∫ t : ℝ in 1..2,
        logDeriv (thetaComplexRescaledFun f) (thetaBoundarySegment2 H t) *
          deriv (thetaBoundarySegment2 H) t) =
        -2 * Real.pi * Complex.I * (thetaInfinityOrder f hf : ℂ) := by
  obtain ⟨R, hR, A₁, hhorizontal⟩ :=
    exists_curveIntegral_thetaInfinityHorizontal_eq_infinityOrder f hf
  obtain ⟨A₂, hzero⟩ := exists_im_ge_thetaRescaledFun_ne_zero f hf
  refine ⟨R, hR, max A₁ A₂, fun H hH hAH hHR ↦ ?_⟩
  have hA₁H : A₁ ≤ H := (le_max_left _ _).trans hAH
  have hA₂H : A₂ ≤ H := (le_max_right _ _).trans hAH
  have hcurve := hhorizontal H hH hA₁H hHR
  rw [thetaInfinityHorizontalPath, curveIntegral_segment] at hcurve
  let g : ℝ → ℂ := fun x ↦
    logDeriv (thetaComplexRescaledFun f) ((x : ℂ) + (H : ℂ) * Complex.I)
  have hgperiod : ∀ x : ℝ, g (x + 2) = g x := by
    intro x
    have h := logDeriv_thetaComplexRescaledFun_add_two f
      (z := (x : ℂ) + (H : ℂ) * Complex.I) (by simpa using hH)
    dsimp only [g]
    convert h using 1 <;> push_cast <;> ring
  have hgcontinuous : Continuous g := by
    apply continuous_iff_continuousAt.2
    intro x
    have hz : 0 < (((x : ℂ) + (H : ℂ) * Complex.I)).im := by simpa using hH
    let z : UpperHalfPlane := ⟨(x : ℂ) + (H : ℂ) * Complex.I, hz⟩
    have hFne : thetaComplexRescaledFun f (z : ℂ) ≠ 0 := by
      rw [thetaComplexRescaledFun_coe]
      exact hzero z (by simpa [z] using hA₂H)
    have hFan : AnalyticAt ℂ (thetaComplexRescaledFun f) (z : ℂ) :=
      analyticOnNhd_thetaComplexRescaledFun f (z : ℂ) z.im_pos
    have hlogc : ContinuousAt (logDeriv (thetaComplexRescaledFun f))
        ((x : ℂ) + (H : ℂ) * Complex.I) :=
      (TauCeti.Contour.analyticAt_logDeriv_of_analyticAt hFan hFne).continuousAt
    change ContinuousAt
      ((logDeriv (thetaComplexRescaledFun f)) ∘
        (fun y : ℝ ↦ (y : ℂ) + (H : ℂ) * Complex.I)) x
    have hline : ContinuousAt (fun y : ℝ ↦ (y : ℂ) + (H : ℂ) * Complex.I) x := by
      fun_prop
    exact ContinuousAt.comp
      (f := fun y : ℝ ↦ (y : ℂ) + (H : ℂ) * Complex.I)
      (g := logDeriv (thetaComplexRescaledFun f)) hlogc hline
  have hgneg : IntervalIntegrable g volume (-(1 : ℝ)) 0 :=
    hgcontinuous.intervalIntegrable _ _
  have hgmid : IntervalIntegrable g volume 0 1 := hgcontinuous.intervalIntegrable _ _
  have hgpos : IntervalIntegrable g volume 1 2 := hgcontinuous.intervalIntegrable _ _
  have hshift : (∫ x : ℝ in -(1 : ℝ)..0, g x) = ∫ x : ℝ in 1..2, g x := by
    calc
      (∫ x : ℝ in -(1 : ℝ)..0, g x) =
          ∫ x : ℝ in -(1 : ℝ)..0, g (x + 2) := by
        apply intervalIntegral.integral_congr
        intro x _
        exact (hgperiod x).symm
      _ = ∫ x : ℝ in 1..2, g x := by
        convert intervalIntegral.integral_comp_add_right (a := -(1 : ℝ)) (b := 0) g 2 using 1 <;>
          norm_num
  have hperiodIntegral : (∫ x : ℝ in -(1 : ℝ)..1, g x) = ∫ x : ℝ in 0..2, g x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hgneg hgmid, hshift,
      add_comm, intervalIntegral.integral_add_adjacent_intervals hgmid hgpos]
  have hstandard : (∫ x : ℝ in 0..2, g x) =
      2 * Real.pi * Complex.I * (thetaInfinityOrder f hf : ℂ) := by
    have hcomp := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
      g (show (2 : ℝ) ≠ 0 by norm_num) 0
    have hcurve' : (∫ t : ℝ in 0..1, g (2 * t) * (2 : ℂ)) =
        2 * Real.pi * Complex.I * (thetaInfinityOrder f hf : ℂ) := by
      calc
        (∫ t : ℝ in 0..1, g (2 * t) * (2 : ℂ)) =
            ∫ t : ℝ in 0..1,
              logarithmicDerivativeForm (thetaComplexRescaledFun f)
                (AffineMap.lineMap ((H : ℂ) * Complex.I)
                  (2 + (H : ℂ) * Complex.I) t)
                ((2 + (H : ℂ) * Complex.I) - (H : ℂ) * Complex.I) := by
          apply intervalIntegral.integral_congr
          intro t _
          simp only [g, logarithmicDerivativeForm_apply,
            AffineMap.lineMap_apply_module, Complex.real_smul]
          congr 2 <;> push_cast <;> ring
        _ = _ := hcurve
    have hcomp' : (∫ x : ℝ in 0..1, g (2 * x)) =
        (1 / 2 : ℝ) • (∫ x : ℝ in 0..2, g x) := by
      simpa using hcomp
    rw [intervalIntegral.integral_mul_const] at hcurve'
    rw [hcomp'] at hcurve'
    calc
      (∫ x : ℝ in 0..2, g x) =
          ((1 / 2 : ℝ) • (∫ x : ℝ in 0..2, g x)) * (2 : ℂ) := by
        simp only [Complex.real_smul]
        push_cast
        ring
      _ = _ := hcurve'
  calc
    (∫ t : ℝ in 1..2,
        logDeriv (thetaComplexRescaledFun f) (thetaBoundarySegment2 H t) *
          deriv (thetaBoundarySegment2 H) t) =
        ∫ t : ℝ in 1..2, g (-2 * t + 3) * (-2 : ℂ) := by
      apply intervalIntegral.integral_congr
      intro t _
      change logDeriv (thetaComplexRescaledFun f) (thetaBoundarySegment2 H t) *
          deriv (thetaBoundarySegment2 H) t = g (-2 * t + 3) * (-2 : ℂ)
      rw [deriv_thetaBoundarySegment2, thetaBoundarySegment2_apply]
      dsimp only [g]
      congr 2
      · push_cast
        ring
    _ = ∫ x : ℝ in 1..(-1), g x := by
      rw [intervalIntegral.integral_mul_const]
      rw [intervalIntegral.integral_comp_mul_add g (show (-2 : ℝ) ≠ 0 by norm_num) 3]
      norm_num
      ring
    _ = -(∫ x : ℝ in -(1 : ℝ)..1, g x) := by
      rw [intervalIntegral.integral_symm]
    _ = -2 * Real.pi * Complex.I * (thetaInfinityOrder f hf : ℂ) := by
      rw [hperiodIntegral, hstandard]
      ring

/-! ## Spatially excised principal values -/

private def thetaBoundaryExcisedIntegral
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon)
    (B H : ℝ) (S : Finset ℂ) (r a b : ℝ) : ℂ :=
  ∫ t : ℝ in a..b,
    if ∃ s ∈ S, ‖thetaBoundary B H t - s‖ ≤ r then 0
    else logDeriv (thetaComplexRescaledFun f) (thetaBoundary B H t) *
      deriv (thetaBoundary B H) t

/-- If the synchronized spatially excised boundary integrals have an eventual fixed value, that
value is the Tau Ceti principal value with the same prescribed excision set.  The integrability
clause is proved here rather than hidden in the fixed-`ε` assembly: off the excision centres the
theta function is analytic and nonzero, and the completed boundary has integrable velocity. -/
theorem hasCauchyPVWith_thetaBoundary_logDeriv_of_eventually_eq
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon)
    {B H : ℝ} (hB : 1 / 2 < B) (hBH : B⁻¹ < H)
    (S : Finset ℂ) (v : ℂ)
    (hoff : ∀ t ∈ Icc (0 : ℝ) 6, thetaBoundary B H t ∉ S →
      AnalyticAt ℂ (thetaComplexRescaledFun f) (thetaBoundary B H t) ∧
        thetaComplexRescaledFun f (thetaBoundary B H t) ≠ 0)
    (heq : ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0),
      (∫ t : ℝ in 0..6,
        if ∃ s ∈ S, ‖thetaBoundary B H t - s‖ ≤ r then 0
        else logDeriv (thetaComplexRescaledFun f) (thetaBoundary B H t) *
          deriv (thetaBoundary B H) t) = v) :
    TauCeti.Contour.HasCauchyPVWith (thetaBoundary B H) 0 6
      (logDeriv (thetaComplexRescaledFun f)) S v := by
  rw [TauCeti.Contour.hasCauchyPVWith_iff]
  refine ⟨?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    have hcont : ContinuousOn (thetaBoundary B H) (uIcc (0 : ℝ) 6) :=
      (continuous_thetaBoundary (by linarith)).continuousOn
    have hderiv : IntervalIntegrable (deriv (thetaBoundary B H)) volume 0 6 :=
      (isPwC1ImmersionOn_thetaBoundary hB hBH).isPiecewiseC1On.intervalIntegrable_deriv
    have hlog : ContinuousOn (logDeriv (thetaComplexRescaledFun f))
        (thetaBoundary B H '' uIcc (0 : ℝ) 6 ∩
          {z | ∀ s ∈ S, r ≤ ‖z - s‖}) := by
      rintro z ⟨⟨t, ht, rfl⟩, hfar⟩
      have ht' : t ∈ Icc (0 : ℝ) 6 := by
        rwa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)] at ht
      have hnot : thetaBoundary B H t ∉ S := fun hs ↦ by
        have hz := hfar _ hs
        rw [sub_self, norm_zero] at hz
        exact (not_le.mpr hr) hz
      exact (TauCeti.Contour.analyticAt_logDeriv_of_analyticAt
        (hoff t ht' hnot).1 (hoff t ht' hnot).2).continuousAt.continuousWithinAt
    exact TauCeti.Contour.intervalIntegrable_excised_of_continuousOn hcont hderiv hlog
  · exact tendsto_const_nhds.congr' (heq.mono fun _ h ↦ h.symm)

/-- Tendsto-form constructor for the theta-boundary principal value.  This is the form used by
the geometric assembly, whose unit-arc excision converges rather than becoming literally constant
at a fixed radius. -/
theorem hasCauchyPVWith_thetaBoundary_logDeriv_of_tendsto
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon)
    {B H : ℝ} (hB : 1 / 2 < B) (hBH : B⁻¹ < H)
    (S : Finset ℂ) (v : ℂ)
    (hoff : ∀ t ∈ Icc (0 : ℝ) 6, thetaBoundary B H t ∉ S →
      AnalyticAt ℂ (thetaComplexRescaledFun f) (thetaBoundary B H t) ∧
        thetaComplexRescaledFun f (thetaBoundary B H t) ≠ 0)
    (htend : Tendsto (fun r ↦
      ∫ t : ℝ in 0..6,
        if ∃ s ∈ S, ‖thetaBoundary B H t - s‖ ≤ r then 0
        else logDeriv (thetaComplexRescaledFun f) (thetaBoundary B H t) *
          deriv (thetaBoundary B H) t)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds v)) :
    TauCeti.Contour.HasCauchyPVWith (thetaBoundary B H) 0 6
      (logDeriv (thetaComplexRescaledFun f)) S v := by
  rw [TauCeti.Contour.hasCauchyPVWith_iff]
  refine ⟨?_, htend⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  have hcont : ContinuousOn (thetaBoundary B H) (uIcc (0 : ℝ) 6) :=
    (continuous_thetaBoundary (by linarith)).continuousOn
  have hderiv : IntervalIntegrable (deriv (thetaBoundary B H)) volume 0 6 :=
    (isPwC1ImmersionOn_thetaBoundary hB hBH).isPiecewiseC1On.intervalIntegrable_deriv
  have hlog : ContinuousOn (logDeriv (thetaComplexRescaledFun f))
      (thetaBoundary B H '' uIcc (0 : ℝ) 6 ∩
        {z | ∀ s ∈ S, r ≤ ‖z - s‖}) := by
    rintro z ⟨⟨t, ht, rfl⟩, hfar⟩
    have ht' : t ∈ Icc (0 : ℝ) 6 := by
      rwa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)] at ht
    have hnot : thetaBoundary B H t ∉ S := fun hs ↦ by
      have hz := hfar _ hs
      rw [sub_self, norm_zero] at hz
      exact (not_le.mpr hr) hz
    exact (TauCeti.Contour.analyticAt_logDeriv_of_analyticAt
      (hoff t ht' hnot).1 (hoff t ht' hnot).2).continuousAt.continuousWithinAt
  exact TauCeti.Contour.intervalIntegrable_excised_of_continuousOn hcont hderiv hlog

/-- Existential-excision form of the preceding assembly constructor. -/
theorem hasCauchyPV_thetaBoundary_logDeriv_of_eventually_eq
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon)
    {B H : ℝ} (hB : 1 / 2 < B) (hBH : B⁻¹ < H)
    (S : Finset ℂ) (v : ℂ)
    (hoff : ∀ t ∈ Icc (0 : ℝ) 6, thetaBoundary B H t ∉ S →
      AnalyticAt ℂ (thetaComplexRescaledFun f) (thetaBoundary B H t) ∧
        thetaComplexRescaledFun f (thetaBoundary B H t) ≠ 0)
    (heq : ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0),
      (∫ t : ℝ in 0..6,
        if ∃ s ∈ S, ‖thetaBoundary B H t - s‖ ≤ r then 0
        else logDeriv (thetaComplexRescaledFun f) (thetaBoundary B H t) *
          deriv (thetaBoundary B H) t) = v) :
    TauCeti.Contour.HasCauchyPV (thetaBoundary B H) 0 6
      (logDeriv (thetaComplexRescaledFun f)) v :=
  (hasCauchyPVWith_thetaBoundary_logDeriv_of_eventually_eq
    f hB hBH S v hoff heq).hasCauchyPV

private def thetaPVReflection (z : ℂ) : ℂ :=
  -starRingEnd ℂ z

@[simp] private theorem thetaPVReflection_involutive (z : ℂ) :
    thetaPVReflection (thetaPVReflection z) = z := by
  simp [thetaPVReflection]

private theorem norm_thetaPVReflection_sub_thetaPVReflection (z w : ℂ) :
    ‖thetaPVReflection z - thetaPVReflection w‖ = ‖z - w‖ := by
  have heq : thetaPVReflection z - thetaPVReflection w =
      -starRingEnd ℂ (z - w) := by
    simp only [thetaPVReflection, map_sub]
    ring
  rw [heq, norm_neg]
  exact norm_star (z - w)

private theorem exists_norm_thetaPVReflection_sub_le_iff {S : Finset ℂ}
    (hrefl : ∀ s ∈ S, thetaPVReflection s ∈ S) (z : ℂ) (r : ℝ) :
    (∃ s ∈ S, ‖thetaPVReflection z - s‖ ≤ r) ↔
      ∃ s ∈ S, ‖z - s‖ ≤ r := by
  constructor
  · rintro ⟨s, hs, hdist⟩
    refine ⟨thetaPVReflection s, hrefl s hs, ?_⟩
    rw [← norm_thetaPVReflection_sub_thetaPVReflection]
    simpa using hdist
  · rintro ⟨s, hs, hdist⟩
    refine ⟨thetaPVReflection s, hrefl s hs, ?_⟩
    rw [norm_thetaPVReflection_sub_thetaPVReflection]
    exact hdist

private theorem thetaPVReflection_thetaBoundarySegment3
    (B H t : ℝ) :
    thetaPVReflection (thetaBoundarySegment3 B H t) =
      thetaBoundarySegment1 B H (3 - t) := by
  apply Complex.ext
  · simp [thetaPVReflection, thetaBoundarySegment1, thetaBoundarySegment3,
      AffineMap.lineMap_apply_module]
  · simp [thetaPVReflection, thetaBoundarySegment1, thetaBoundarySegment3,
      AffineMap.lineMap_apply_module]
    ring

private theorem thetaPVReflection_rightUnitArcPoint (u : ℝ) :
    thetaPVReflection (rightUnitArcPoint u) = -(rightUnitArcPoint u)⁻¹ := by
  unfold thetaPVReflection
  rw [Complex.inv_eq_conj (by simp [rightUnitArcPoint])]

private theorem mem_union_image_thetaPVReflection
    (Z : Finset ℂ) {s : ℂ} (hs : s ∈ Z ∪ Z.image thetaPVReflection) :
    thetaPVReflection s ∈ Z ∪ Z.image thetaPVReflection := by
  rw [Finset.mem_union] at hs ⊢
  rcases hs with hsZ | hsJ
  · exact Or.inr (Finset.mem_image.mpr ⟨s, hsZ, rfl⟩)
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hsJ
    exact Or.inl (by simpa using hz)

private theorem hasCauchyPVWith_thetaBoundary_of_integrable
    {kappa theta : ℝ} {epsilon : ℂ}
    {f : AutomorphicSeries kappa theta epsilon} {hf : f ≠ 0}
    (d : ThetaBoundaryArgumentPrincipleData f hf)
    (S : Finset ℂ) {a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ Icc (0 : ℝ) 6)
    (hint : IntervalIntegrable (fun t ↦
      logDeriv (thetaComplexRescaledFun f) (thetaBoundary d.B d.H t) *
        deriv (thetaBoundary d.B d.H) t) volume a b) :
    TauCeti.Contour.HasCauchyPVWith (thetaBoundary d.B d.H) a b
      (logDeriv (thetaComplexRescaledFun f)) S
      (∫ t : ℝ in a..b,
        logDeriv (thetaComplexRescaledFun f) (thetaBoundary d.B d.H t) *
          deriv (thetaBoundary d.B d.H) t) := by
  apply TauCeti.Contour.HasCauchyPVWith.of_integrable_of_finite_crossings S
  · exact (continuous_thetaBoundary (by linarith [d.hB])).aemeasurable.mono_measure
      Measure.restrict_le_self
  · exact hint
  · intro s _hs
    exact (d.immersion.finite_crossings (z₀ := s)).subset (by
      rintro t ⟨ht, hts⟩
      rw [uIoc_of_le hab] at ht
      refine ⟨?_, hts⟩
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)]
      exact hsub ⟨ht.1.le, ht.2⟩)

private theorem intervalIntegrable_thetaBoundary_logDeriv_of_ne_zero
    {kappa theta : ℝ} {epsilon : ℂ}
    {f : AutomorphicSeries kappa theta epsilon} {hf : f ≠ 0}
    (d : ThetaBoundaryArgumentPrincipleData f hf)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ Icc (0 : ℝ) 6)
    (hne : ∀ t ∈ Icc a b,
      thetaComplexRescaledFun f (thetaBoundary d.B d.H t) ≠ 0) :
    IntervalIntegrable (fun t ↦
      logDeriv (thetaComplexRescaledFun f) (thetaBoundary d.B d.H t) *
        deriv (thetaBoundary d.B d.H) t) volume a b := by
  have hcurve : ContinuousOn (thetaBoundary d.B d.H) (uIcc a b) :=
    (continuous_thetaBoundary (by linarith [d.hB])).continuousOn
  have hderiv : IntervalIntegrable (deriv (thetaBoundary d.B d.H)) volume a b := by
    apply d.immersion.isPiecewiseC1On.intervalIntegrable_deriv.mono_set
    rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)]
    exact hsub
  have hlog : ContinuousOn (logDeriv (thetaComplexRescaledFun f))
      ((thetaBoundary d.B d.H) '' uIcc a b) := by
    rintro z ⟨t, ht, rfl⟩
    have htIcc : t ∈ Icc a b := by rwa [uIcc_of_le hab] at ht
    have htall : t ∈ uIcc (0 : ℝ) 6 := by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)]
      exact hsub htIcc
    exact (TauCeti.Contour.analyticAt_logDeriv_of_analyticAt
      (analyticOnNhd_thetaComplexRescaledFun f _
        (thetaBoundary_im_pos d.hB d.hBH htall))
      (hne t htIcc)).continuousAt.continuousWithinAt
  have hint := TauCeti.Contour.intervalIntegrable_excised_of_continuousOn
    (S := (∅ : Finset ℂ)) (ε := 1) hcurve hderiv (by simpa using hlog)
  simpa using hint

private theorem intervalIntegrable_excised_thetaBoundary
    {kappa theta : ℝ} {epsilon : ℂ}
    {f : AutomorphicSeries kappa theta epsilon} {hf : f ≠ 0}
    (d : ThetaBoundaryArgumentPrincipleData f hf)
    (S : Finset ℂ) (hzeros : ∀ z ∈ d.zeros, z ∈ S)
    {r : ℝ} (hr : 0 < r) :
    IntervalIntegrable (fun t : ℝ ↦
      if ∃ s ∈ S, ‖thetaBoundary d.B d.H t - s‖ ≤ r then 0
      else logDeriv (thetaComplexRescaledFun f) (thetaBoundary d.B d.H t) *
        deriv (thetaBoundary d.B d.H) t) volume 0 6 := by
  have hcont : ContinuousOn (thetaBoundary d.B d.H) (uIcc (0 : ℝ) 6) :=
    (continuous_thetaBoundary (by linarith [d.hB])).continuousOn
  have hderiv : IntervalIntegrable (deriv (thetaBoundary d.B d.H)) volume 0 6 :=
    d.immersion.isPiecewiseC1On.intervalIntegrable_deriv
  have hlog : ContinuousOn (logDeriv (thetaComplexRescaledFun f))
      (thetaBoundary d.B d.H '' uIcc (0 : ℝ) 6 ∩
        {z | ∀ s ∈ S, r ≤ ‖z - s‖}) := by
    rintro z ⟨⟨t, ht, rfl⟩, hfar⟩
    have hzU := d.boundary_mem_U t ht
    have hnot : thetaBoundary d.B d.H t ∉ d.zeros := fun hz ↦ by
      have hdist := hfar _ (hzeros _ hz)
      rw [sub_self, norm_zero] at hdist
      exact (not_le.mpr hr) hdist
    exact (TauCeti.Contour.analyticAt_logDeriv_of_analyticAt
      (d.offZeros _ hzU hnot).1 (d.offZeros _ hzU hnot).2).continuousAt.continuousWithinAt
  exact TauCeti.Contour.intervalIntegrable_excised_of_continuousOn hcont hderiv hlog

private theorem hasCauchyPVWith_thetaBoundary_of_tendsto
    {kappa theta : ℝ} {epsilon : ℂ}
    {f : AutomorphicSeries kappa theta epsilon} {hf : f ≠ 0}
    (d : ThetaBoundaryArgumentPrincipleData f hf)
    (S : Finset ℂ) (hzeros : ∀ z ∈ d.zeros, z ∈ S)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ Icc (0 : ℝ) 6)
    {v : ℂ}
    (htend : Tendsto (fun r ↦
      ∫ t : ℝ in a..b,
        if ∃ s ∈ S, ‖thetaBoundary d.B d.H t - s‖ ≤ r then 0
        else logDeriv (thetaComplexRescaledFun f) (thetaBoundary d.B d.H t) *
          deriv (thetaBoundary d.B d.H) t)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds v)) :
    TauCeti.Contour.HasCauchyPVWith (thetaBoundary d.B d.H) a b
      (logDeriv (thetaComplexRescaledFun f)) S v := by
  rw [TauCeti.Contour.hasCauchyPVWith_iff]
  refine ⟨?_, htend⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  exact (intervalIntegrable_excised_thetaBoundary d S hzeros hr).mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)]
    exact hsub)

private theorem intervalIntegrable_excised_thetaUnitCircle
    {kappa theta : ℝ} {epsilon : ℂ}
    {f : AutomorphicSeries kappa theta epsilon} {hf : f ≠ 0}
    (d : ThetaBoundaryArgumentPrincipleData f hf)
    (S : Finset ℂ) (hzeros : ∀ z ∈ d.zeros, z ∈ S)
    {r : ℝ} (hr : 0 < r) :
    IntervalIntegrable (fun u : ℝ ↦
      if ∃ s ∈ S, ‖circleMap 0 1 u - s‖ ≤ r then 0
      else logDeriv (thetaComplexRescaledFun f) (circleMap 0 1 u) *
        deriv (circleMap 0 1) u) volume
      (thetaCuspCutAngle d.B) (Real.pi - thetaCuspCutAngle d.B) := by
  let a := thetaCuspCutAngle d.B
  have ha : 0 < a := thetaCuspCutAngle_pos (by linarith [d.hB])
  have hapi : a < Real.pi / 2 := by
    dsimp only [a]
    linarith [two_mul_thetaCuspCutAngle_lt_pi d.hB]
  have hcurve : ContinuousOn (circleMap 0 1) (uIcc a (Real.pi - a)) := by fun_prop
  have hderiv : IntervalIntegrable (deriv (circleMap 0 1)) volume a (Real.pi - a) := by
    have hc : Continuous (fun u : ℝ ↦ circleMap 0 1 u * Complex.I) := by fun_prop
    exact (hc.congr fun u ↦ (deriv_circleMap 0 1 u).symm).intervalIntegrable _ _
  have hlog : ContinuousOn (logDeriv (thetaComplexRescaledFun f))
      (circleMap 0 1 '' uIcc a (Real.pi - a) ∩
        {z | ∀ s ∈ S, r ≤ ‖z - s‖}) := by
    rintro z ⟨⟨u, hu, rfl⟩, hfar⟩
    have hu' : u ∈ Icc a (Real.pi - a) := by
      rwa [uIcc_of_le (by linarith)] at hu
    have hu0 : 0 < u := ha.trans_le hu'.1
    have hupi : u < Real.pi := hu'.2.trans_lt (by linarith)
    have him : 0 < (circleMap 0 1 u).im := by
      simpa [circleMap, Complex.exp_ofReal_mul_I_im] using
        Real.sin_pos_of_pos_of_lt_pi hu0 hupi
    have hne : thetaComplexRescaledFun f (circleMap 0 1 u) ≠ 0 := by
      intro hz
      have hmemClosed : circleMap 0 1 u ∈ thetaClosedInteriorZeroSet f := by
        refine ⟨him, ?_, ?_, hz⟩
        · calc
            |(circleMap 0 1 u).re| ≤ ‖circleMap 0 1 u‖ := Complex.abs_re_le_norm _
            _ = 1 := by simp [circleMap]
        · simp [circleMap]
      have hmemS := hzeros _ (d.closedInteriorZero_mem _ hmemClosed)
      have hdist := hfar _ hmemS
      rw [sub_self, norm_zero] at hdist
      linarith [hr]
    exact (TauCeti.Contour.analyticAt_logDeriv_of_analyticAt
      (analyticOnNhd_thetaComplexRescaledFun f _ him) hne).continuousAt.continuousWithinAt
  exact TauCeti.Contour.intervalIntegrable_excised_of_continuousOn hcurve hderiv hlog

private theorem intervalIntegral_excised_congr_of_eqOn
    {γ₁ γ₂ : ℝ → ℂ} {a b r : ℝ} (hab : a ≤ b)
    (heq : EqOn γ₁ γ₂ (Icc a b)) (g : ℂ → ℂ) (S : Finset ℂ) :
    (∫ t : ℝ in a..b,
      if ∃ s ∈ S, ‖γ₁ t - s‖ ≤ r then 0 else g (γ₁ t) * deriv γ₁ t) =
      ∫ t : ℝ in a..b,
        if ∃ s ∈ S, ‖γ₂ t - s‖ ≤ r then 0 else g (γ₂ t) * deriv γ₂ t := by
  apply intervalIntegral.integral_congr_uIoo
  intro t ht
  rw [uIoo_of_le hab] at ht
  have hpoint := heq ⟨ht.1.le, ht.2.le⟩
  have hderiv := (heq.mono Ioo_subset_Icc_self).deriv isOpen_Ioo ht
  change (if ∃ s ∈ S, ‖γ₁ t - s‖ ≤ r then 0 else g (γ₁ t) * deriv γ₁ t) =
    if ∃ s ∈ S, ‖γ₂ t - s‖ ≤ r then 0 else g (γ₂ t) * deriv γ₂ t
  rw [hpoint, hderiv]

/-- Fixed-radius cancellation of the translated vertical sides.  The hypothesis is exactly the
spatial-excision synchronization condition: at paired parameters, the two Euclidean-ball tests
against `S` agree.  Consequently this theorem remains valid even when the individual side
integrals have logarithmic poles. -/
theorem intervalIntegral_excised_thetaBoundary_verticals_cancel
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon)
    {B H r : ℝ} (hB : 1 / 2 < B) (hBH : B⁻¹ < H) (S : Finset ℂ)
    (hsync : ∀ t ∈ Icc (2 : ℝ) 3,
      (∃ s ∈ S, ‖thetaBoundarySegment3 B H t - s‖ ≤ r) ↔
        ∃ s ∈ S, ‖thetaBoundarySegment1 B H (3 - t) - s‖ ≤ r) :
    (∫ t : ℝ in 0..1,
        if ∃ s ∈ S, ‖thetaBoundarySegment1 B H t - s‖ ≤ r then 0
        else logDeriv (thetaComplexRescaledFun f) (thetaBoundarySegment1 B H t) *
          deriv (thetaBoundarySegment1 B H) t) +
      (∫ t : ℝ in 2..3,
        if ∃ s ∈ S, ‖thetaBoundarySegment3 B H t - s‖ ≤ r then 0
        else logDeriv (thetaComplexRescaledFun f) (thetaBoundarySegment3 B H t) *
          deriv (thetaBoundarySegment3 B H) t) = 0 := by
  let G : ℝ → ℂ := fun t ↦
    if ∃ s ∈ S, ‖thetaBoundarySegment1 B H t - s‖ ≤ r then 0
    else logDeriv (thetaComplexRescaledFun f) (thetaBoundarySegment1 B H t) *
      deriv (thetaBoundarySegment1 B H) t
  have hpoint : ∀ t ∈ Icc (2 : ℝ) 3,
      (if ∃ s ∈ S, ‖thetaBoundarySegment3 B H t - s‖ ≤ r then 0
       else logDeriv (thetaComplexRescaledFun f) (thetaBoundarySegment3 B H t) *
        deriv (thetaBoundarySegment3 B H) t) = -G (3 - t) := by
    intro t ht
    by_cases hex : ∃ s ∈ S, ‖thetaBoundarySegment3 B H t - s‖ ≤ r
    · rw [ite_eq_left hex]
      have hex' := (hsync t ht).mp hex
      simp only [G, ite_eq_left hex', neg_zero]
    · rw [ite_eq_right hex]
      have hex' : ¬(∃ s ∈ S,
          ‖thetaBoundarySegment1 B H (3 - t) - s‖ ≤ r) :=
        fun h ↦ hex ((hsync t ht).mpr h)
      have hG : G (3 - t) =
          logDeriv (thetaComplexRescaledFun f) (thetaBoundarySegment1 B H (3 - t)) *
            deriv (thetaBoundarySegment1 B H) (3 - t) := by
        simp only [G, ite_eq_right hex']
      rw [hG]
      have him : 0 < (thetaBoundarySegment3 B H t).im := by
        rw [← eqOn_thetaBoundarySegment3 B H ht]
        exact thetaBoundary_im_pos hB hBH
          (by
            rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)]
            exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      have hper := logDeriv_thetaComplexRescaledFun_add_two f
        (z := thetaBoundarySegment3 B H t) him
      rw [thetaBoundarySegment1_three_sub]
      rw [hper, deriv_thetaBoundarySegment1, deriv_thetaBoundarySegment3]
      push_cast
      ring
  have hthird :
      (∫ t : ℝ in 2..3,
        if ∃ s ∈ S, ‖thetaBoundarySegment3 B H t - s‖ ≤ r then 0
        else logDeriv (thetaComplexRescaledFun f) (thetaBoundarySegment3 B H t) *
          deriv (thetaBoundarySegment3 B H) t) =
        -(∫ t : ℝ in 0..1, G t) := by
    rw [intervalIntegral.integral_congr (fun t ht ↦ hpoint t (by
      rwa [uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at ht)),
      intervalIntegral.integral_neg]
    have hcomp := intervalIntegral.integral_comp_mul_add (a := (2 : ℝ)) (b := 3)
      G (show (-1 : ℝ) ≠ 0 by norm_num) 3
    have hcomp' : (∫ t : ℝ in 2..3, G (3 - t)) = ∫ t : ℝ in 0..1, G t := by
      rw [show (fun t : ℝ ↦ G (3 - t)) = fun t ↦ G (-1 * t + 3) by
        funext t
        congr 1
        ring]
      rw [hcomp]
      norm_num
      rw [intervalIntegral.integral_symm]
      ring
    rw [hcomp']
  change (∫ t : ℝ in 0..1, G t) + _ = 0
  rw [hthird]
  ring

/-! ## The two cusp-one pieces -/

/-- The two oriented cusp-one pieces are the negative centered paper-chart pullback.  This is the
exact reparameterization needed to use `exists_thetaCuspContour_add_unitArc_eq`; the translated
left piece is first returned to the right paper chart by width-two periodicity. -/
theorem intervalIntegral_thetaBoundary_cusp_segments_eq_neg_centeredPullback
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) {B : ℝ} (hB : 0 < B)
    (hzero : ∀ x : ℝ, thetaComplexRescaledFun f (thetaPaperCuspPoint B x) ≠ 0) :
    (∫ t : ℝ in 3..4,
      logDeriv (thetaComplexRescaledFun f) (thetaBoundarySegment4 B t) *
        deriv (thetaBoundarySegment4 B) t) +
      (∫ t : ℝ in 5..6,
        logDeriv (thetaComplexRescaledFun f) (thetaBoundarySegment6 B t) *
          deriv (thetaBoundarySegment6 B) t) =
      -(∫ x : ℝ in -(1 / 2 : ℝ)..(1 / 2 : ℝ),
        logDeriv (fun w : ℂ ↦ thetaComplexRescaledFun f (1 - w⁻¹))
          ((x : ℂ) + (B : ℂ) * Complex.I)) := by
  let F : ℂ → ℂ := thetaComplexRescaledFun f
  let P : ℝ → ℂ := fun x ↦
    logDeriv (fun w : ℂ ↦ F (1 - w⁻¹))
      ((x : ℂ) + (B : ℂ) * Complex.I)
  let G : ℝ → ℂ := fun x ↦
    logDeriv F (thetaPaperCuspPoint B x) * thetaPaperCuspVelocity B x
  have hPG : ∀ x : ℝ, P x = G x := by
    intro x
    let w : ℂ := (x : ℂ) + (B : ℂ) * Complex.I
    have hw : w ≠ 0 := by
      intro hw0
      have him := congrArg Complex.im hw0
      simp [w, hB.ne'] at him
    have him : 0 < (1 - w⁻¹).im := by
      simpa [w, thetaPaperCuspPoint] using
        thetaPaperCuspPoint_im_pos (B := B) (x := x) hB
    have hFdiff : DifferentiableAt ℂ F (1 - w⁻¹) :=
      (analyticOnNhd_thetaComplexRescaledFun f (1 - w⁻¹) him).differentiableAt
    have hinner : DifferentiableAt ℂ (fun z : ℂ ↦ 1 - z⁻¹) w := by fun_prop
    have hcomp := logDeriv_comp (x := w) hFdiff hinner
    have hderiv : deriv (fun z : ℂ ↦ 1 - z⁻¹) w = w⁻¹ * w⁻¹ := by
      rw [show (fun z : ℂ ↦ 1 - z⁻¹) = fun z ↦ 1 - Inv.inv z by rfl]
      simp [deriv_inv]
      ring
    dsimp only [P, G]
    rw [show ((x : ℂ) + (B : ℂ) * Complex.I) = w by rfl]
    change logDeriv (F ∘ fun z : ℂ ↦ 1 - z⁻¹) w =
      logDeriv F (1 - w⁻¹) * (w⁻¹ * w⁻¹)
    rw [hcomp, hderiv]
  have hGcontinuous : Continuous G := by
    apply continuous_iff_continuousAt.2
    intro x
    have him : 0 < (thetaPaperCuspPoint B x).im :=
      thetaPaperCuspPoint_im_pos hB
    have hlog : ContinuousAt (logDeriv F) (thetaPaperCuspPoint B x) :=
      (TauCeti.Contour.analyticAt_logDeriv_of_analyticAt
        (analyticOnNhd_thetaComplexRescaledFun f _ him) (hzero x)).continuousAt
    have hp : ContinuousAt (thetaPaperCuspPoint B) x :=
      (contDiff_thetaPaperCuspPoint (n := 1) hB).continuous.continuousAt
    have hv : ContinuousAt (thetaPaperCuspVelocity B) x := by
      unfold thetaPaperCuspVelocity
      apply ContinuousAt.mul
      · apply ContinuousAt.inv₀ (by fun_prop)
        intro hz
        have himz := congrArg Complex.im hz
        simp [hB.ne'] at himz
      · apply ContinuousAt.inv₀ (by fun_prop)
        intro hz
        have himz := congrArg Complex.im hz
        simp [hB.ne'] at himz
    exact (hlog.comp hp).mul hv
  have hPcontinuous : Continuous P :=
    hGcontinuous.congr fun x ↦ (hPG x).symm
  have hPneg : IntervalIntegrable P volume (-(1 / 2 : ℝ)) 0 :=
    hPcontinuous.intervalIntegrable _ _
  have hPpos : IntervalIntegrable P volume 0 (1 / 2 : ℝ) :=
    hPcontinuous.intervalIntegrable _ _
  have hseg4 :
      (∫ t : ℝ in 3..4,
        logDeriv F (thetaBoundarySegment4 B t) *
          deriv (thetaBoundarySegment4 B) t) =
        -(∫ x : ℝ in -(1 / 2 : ℝ)..0, P x) := by
    have hpoint : ∀ t : ℝ,
        logDeriv F (thetaBoundarySegment4 B t) *
            deriv (thetaBoundarySegment4 B) t =
          ((-1 / 2 : ℝ) : ℂ) * G ((3 - t) / 2) := by
      intro t
      have him : 0 < (thetaPaperCuspPoint B ((3 - t) / 2) - 2).im := by
        simpa using thetaPaperCuspPoint_im_pos (B := B) (x := (3 - t) / 2) hB
      have hper := logDeriv_thetaComplexRescaledFun_add_two f
        (z := thetaPaperCuspPoint B ((3 - t) / 2) - 2) him
      rw [show thetaPaperCuspPoint B ((3 - t) / 2) - 2 + 2 =
        thetaPaperCuspPoint B ((3 - t) / 2) by ring] at hper
      dsimp only [F, G]
      rw [thetaBoundarySegment4, (hasDerivAt_thetaBoundarySegment4 hB t).deriv,
        hper]
      ring
    rw [intervalIntegral.integral_congr (fun t _ ↦ hpoint t),
      intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.smul_integral_comp_mul_add
      (a := (3 : ℝ)) (b := 4) G (-1 / 2 : ℝ) (3 / 2 : ℝ)
    have hcomp' : (((-1 / 2 : ℝ) : ℂ) *
        ∫ t : ℝ in 3..4, G ((-1 / 2 : ℝ) * t + 3 / 2)) =
        ∫ x : ℝ in 0..-(1 / 2 : ℝ), G x := by
      convert hcomp using 1 <;> simp [Complex.real_smul] <;> norm_num
    rw [show (fun t : ℝ ↦ G ((3 - t) / 2)) =
        fun t ↦ G ((-1 / 2 : ℝ) * t + 3 / 2) by
      funext t
      congr 1
      ring]
    rw [hcomp', intervalIntegral.integral_symm]
    apply congrArg Neg.neg
    apply intervalIntegral.integral_congr
    intro x _
    exact (hPG x).symm
  have hseg6 :
      (∫ t : ℝ in 5..6,
        logDeriv F (thetaBoundarySegment6 B t) *
          deriv (thetaBoundarySegment6 B) t) =
        -(∫ x : ℝ in 0..(1 / 2 : ℝ), P x) := by
    have hpoint : ∀ t : ℝ,
        logDeriv F (thetaBoundarySegment6 B t) *
            deriv (thetaBoundarySegment6 B) t =
          ((-1 / 2 : ℝ) : ℂ) * G ((6 - t) / 2) := by
      intro t
      dsimp only [F, G]
      rw [thetaBoundarySegment6, (hasDerivAt_thetaBoundarySegment6 hB t).deriv]
      ring
    rw [intervalIntegral.integral_congr (fun t _ ↦ hpoint t),
      intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.smul_integral_comp_mul_add
      (a := (5 : ℝ)) (b := 6) G (-1 / 2 : ℝ) 3
    have hcomp' : (((-1 / 2 : ℝ) : ℂ) *
        ∫ t : ℝ in 5..6, G ((-1 / 2 : ℝ) * t + 3)) =
        ∫ x : ℝ in (1 / 2 : ℝ)..0, G x := by
      convert hcomp using 1 <;> simp [Complex.real_smul] <;> norm_num
    rw [show (fun t : ℝ ↦ G ((6 - t) / 2)) =
        fun t ↦ G ((-1 / 2 : ℝ) * t + 3) by
      funext t
      congr 1
      ring]
    rw [hcomp', intervalIntegral.integral_symm]
    apply congrArg Neg.neg
    apply intervalIntegral.integral_congr
    intro x _
    exact (hPG x).symm
  change (∫ t : ℝ in 3..4,
      logDeriv F (thetaBoundarySegment4 B t) * deriv (thetaBoundarySegment4 B) t) +
    (∫ t : ℝ in 5..6,
      logDeriv F (thetaBoundarySegment6 B t) * deriv (thetaBoundarySegment6 B) t) = _
  rw [hseg4, hseg6, ← neg_add]
  rw [intervalIntegral.integral_add_adjacent_intervals hPneg hPpos]

/-! ## The inversion-paired unit arc -/

/-- The exponential parametrization of the upper unit arc is injective on every subinterval of
`[0,π]`. -/
theorem injOn_rightUnitArcPoint_Icc {a b : ℝ}
    (ha : 0 ≤ a) (_hab : a ≤ b) (hb : b ≤ Real.pi) :
    InjOn rightUnitArcPoint (Icc a b) := by
  intro x hx y hy hxy
  apply Real.strictAntiOn_cos.injOn
    ⟨ha.trans hx.1, hx.2.trans hb⟩ ⟨ha.trans hy.1, hy.2.trans hb⟩
  have hre := congrArg Complex.re hxy
  simpa [rightUnitArcPoint, Complex.exp_ofReal_mul_I_re] using hre

/-- Spatial excision on the right half of the unit arc loses no angular measure in the limit. -/
theorem tendsto_intervalIntegral_excisionIndicator_rightUnitArcPoint
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi)
    (S : Finset ℂ) :
    Tendsto (fun r ↦ ∫ t : ℝ in a..b,
      if ∃ s ∈ S, ‖rightUnitArcPoint t - s‖ ≤ r then (0 : ℝ) else 1)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (b - a)) := by
  exact TauCeti.Contour.tendsto_intervalIntegral_excisionIndicator
    (by unfold rightUnitArcPoint; fun_prop) hab S
    (TauCeti.Contour.measure_setOf_mem_eq_zero_of_injOn
      (injOn_rightUnitArcPoint_Icc ha hab hb) S)

private theorem circleMap_zero_one_eq_rightUnitArcPoint (u : ℝ) :
    circleMap 0 1 u = rightUnitArcPoint u := by
  simp [circleMap, rightUnitArcPoint]

private theorem circleMap_pi_sub_eq_neg_rightUnitArcPoint_inv (u : ℝ) :
    circleMap 0 1 (Real.pi - u) = -(rightUnitArcPoint u)⁻¹ := by
  simp only [circleMap, zero_add, rightUnitArcPoint]
  rw [← Complex.exp_neg]
  rw [show -Complex.exp (-((u : ℂ) * Complex.I)) =
      Complex.exp ((Real.pi : ℂ) * Complex.I) *
        Complex.exp (-((u : ℂ) * Complex.I)) by
    rw [Complex.exp_pi_mul_I]
    ring]
  rw [← Complex.exp_add]
  push_cast
  ring_nf

/-- The spatially excised clockwise unit-circle segment is exactly the inversion-paired density
on the right half-arc.  The one radius is synchronized by `hsync`; in particular, this statement
does not split a singular boundary integral into two independently excised principal values. -/
theorem intervalIntegral_excised_thetaBoundarySegment5_eq_pairedDensity
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon)
    {B r : ℝ} (hB : 1 / 2 < B) (S : Finset ℂ)
    (hsync : ∀ u ∈ Icc (thetaCuspCutAngle B) (Real.pi / 2),
      (∃ s ∈ S, ‖-(rightUnitArcPoint u)⁻¹ - s‖ ≤ r) ↔
        ∃ s ∈ S, ‖rightUnitArcPoint u - s‖ ≤ r)
    (hint : IntervalIntegrable (fun u : ℝ ↦
      if ∃ s ∈ S, ‖circleMap 0 1 u - s‖ ≤ r then 0
      else logDeriv (thetaComplexRescaledFun f) (circleMap 0 1 u) *
        deriv (circleMap 0 1) u) volume
      (thetaCuspCutAngle B) (Real.pi - thetaCuspCutAngle B)) :
    (∫ t : ℝ in 4..5,
      if ∃ s ∈ S, ‖thetaBoundarySegment5 B t - s‖ ≤ r then 0
      else logDeriv (thetaComplexRescaledFun f) (thetaBoundarySegment5 B t) *
        deriv (thetaBoundarySegment5 B) t) =
      ∫ u : ℝ in thetaCuspCutAngle B..Real.pi / 2,
        if ∃ s ∈ S, ‖rightUnitArcPoint u - s‖ ≤ r then 0
        else thetaUnitArcPairedDensity f u := by
  let a : ℝ := thetaCuspCutAngle B
  let c : ℝ := 2 * a - Real.pi
  let G : ℝ → ℂ := fun u ↦
    if ∃ s ∈ S, ‖circleMap 0 1 u - s‖ ≤ r then 0
    else logDeriv (thetaComplexRescaledFun f) (circleMap 0 1 u) *
      deriv (circleMap 0 1) u
  have hc : c ≠ 0 := by
    dsimp only [c, a]
    exact sub_ne_zero.mpr (two_mul_thetaCuspCutAngle_lt_pi hB).ne
  have hseg : ∀ t : ℝ,
      (if ∃ s ∈ S, ‖thetaBoundarySegment5 B t - s‖ ≤ r then 0
      else logDeriv (thetaComplexRescaledFun f) (thetaBoundarySegment5 B t) *
        deriv (thetaBoundarySegment5 B) t) =
        (c : ℂ) * G (c * t + (Real.pi - a - 4 * c)) := by
    intro t
    have hpoint : thetaBoundarySegment5 B t =
        circleMap 0 1 (c * t + (Real.pi - a - 4 * c)) := by
      simp only [thetaBoundarySegment5]
      congr 1
      dsimp only [c, a]
      ring
    rw [hpoint]
    dsimp only [G]
    by_cases hex : ∃ s ∈ S,
        ‖circleMap 0 1 (c * t + (Real.pi - a - 4 * c)) - s‖ ≤ r
    · simp [hex]
    · rw [ite_eq_right hex, ite_eq_right hex]
      rw [(hasDerivAt_thetaBoundarySegment5 B t).deriv, deriv_circleMap]
      rw [hpoint]
      dsimp only [c, a]
      push_cast
      ring
  have hwhole :
      (∫ t : ℝ in 4..5,
        if ∃ s ∈ S, ‖thetaBoundarySegment5 B t - s‖ ≤ r then 0
        else logDeriv (thetaComplexRescaledFun f) (thetaBoundarySegment5 B t) *
          deriv (thetaBoundarySegment5 B) t) =
        ∫ u : ℝ in (Real.pi - a)..a, G u := by
    rw [intervalIntegral.integral_congr (fun t _ ↦ hseg t),
      intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.smul_integral_comp_mul_add
      (a := (4 : ℝ)) (b := 5) G c (Real.pi - a - 4 * c)
    have hcomp' : (c : ℂ) * (∫ t : ℝ in 4..5,
        G (c * t + (Real.pi - a - 4 * c))) =
        ∫ u : ℝ in c * 4 + (Real.pi - a - 4 * c)..
          c * 5 + (Real.pi - a - 4 * c), G u := by
      simpa only [Complex.real_smul] using hcomp
    convert hcomp' using 1 <;> dsimp only [c] <;> ring
  have ha : 0 < a := thetaCuspCutAngle_pos (by linarith)
  have hapi : a < Real.pi / 2 := by
    dsimp only [a]
    linarith [two_mul_thetaCuspCutAngle_lt_pi hB]
  have hleftInt : IntervalIntegrable G volume a (Real.pi / 2) := by
    exact hint.mono_set (by
      rw [uIcc_of_le hapi.le, uIcc_of_le]
      · exact Icc_subset_Icc le_rfl (by linarith)
      · linarith)
  have hrightInt : IntervalIntegrable G volume (Real.pi / 2) (Real.pi - a) := by
    exact hint.mono_set (by
      rw [uIcc_of_le, uIcc_of_le]
      · exact Icc_subset_Icc (by linarith) le_rfl
      · linarith
      · linarith)
  rw [hwhole, intervalIntegral.integral_symm]
  rw [← intervalIntegral.integral_add_adjacent_intervals hleftInt hrightInt]
  have hrightReparam : (∫ u : ℝ in Real.pi / 2..Real.pi - a, G u) =
      ∫ u : ℝ in a..Real.pi / 2, G (Real.pi - u) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (a := a) (b := Real.pi / 2) G Real.pi
    convert hcomp.symm using 1 <;> ring
  rw [hrightReparam]
  have hcompInt : IntervalIntegrable (fun u ↦ G (Real.pi - u)) volume a (Real.pi / 2) := by
    convert (hrightInt.comp_sub_left Real.pi).symm using 1 <;> ring
  have hneg : -((∫ u : ℝ in a..Real.pi / 2, G u) +
      ∫ u : ℝ in a..Real.pi / 2, G (Real.pi - u)) =
      (-(∫ u : ℝ in a..Real.pi / 2, G u)) +
        (-(∫ u : ℝ in a..Real.pi / 2, G (Real.pi - u))) := by ring
  rw [hneg, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_neg]
  have hcombine :
      (∫ u : ℝ in a..Real.pi / 2, -G u) +
          ∫ u : ℝ in a..Real.pi / 2, -G (Real.pi - u) =
        ∫ u : ℝ in a..Real.pi / 2, (-G u + -G (Real.pi - u)) := by
    simpa only [Pi.neg_apply] using
      (intervalIntegral.integral_add hleftInt.neg hcompInt.neg).symm
  rw [hcombine]
  change (∫ u : ℝ in a..Real.pi / 2, (-G u + -G (Real.pi - u))) =
    ∫ u : ℝ in a..Real.pi / 2,
      if ∃ s ∈ S, ‖rightUnitArcPoint u - s‖ ≤ r then 0
      else thetaUnitArcPairedDensity f u
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hapi.le] at hu
  have hsyncu := hsync u hu
  have hright : circleMap 0 1 u = rightUnitArcPoint u :=
    circleMap_zero_one_eq_rightUnitArcPoint u
  have hleft : circleMap 0 1 (Real.pi - u) = -(rightUnitArcPoint u)⁻¹ :=
    circleMap_pi_sub_eq_neg_rightUnitArcPoint_inv u
  by_cases hex : ∃ s ∈ S, ‖rightUnitArcPoint u - s‖ ≤ r
  · have hexleft := hsyncu.mpr hex
    simp [G, hright, hleft, hex, hexleft]
  · have hexleft : ¬(∃ s ∈ S, ‖-(rightUnitArcPoint u)⁻¹ - s‖ ≤ r) :=
      fun h ↦ hex (hsyncu.mp h)
    simp only [G, hright, hleft, ite_eq_right hex, ite_eq_right hexleft,
      thetaUnitArcPairedDensity, deriv_circleMap]
    ring

/-- The synchronized paired unit-arc contribution tends to its full constant value.  `hcapture`
says that every zero on the chosen right half-arc is among the excision centres.  The inversion
law then makes the sum of the two surviving logarithmic-derivative densities equal to `i·κ`, while
the preceding theorem shows that the deleted angular measure tends to zero. -/
theorem tendsto_intervalIntegral_excised_thetaUnitArcPairedDensity
    {kappa theta delta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon)
    (hphase : epsilon = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta))
    {a : ℝ} (ha : 0 < a) (hapi : a ≤ Real.pi / 2) (S : Finset ℂ)
    (hcapture : ∀ t ∈ Icc a (Real.pi / 2),
      thetaComplexRescaledFun f (rightUnitArcPoint t) = 0 → rightUnitArcPoint t ∈ S) :
    Tendsto (fun r ↦ ∫ t : ℝ in a..Real.pi / 2,
      if ∃ s ∈ S, ‖rightUnitArcPoint t - s‖ ≤ r then 0
      else thetaUnitArcPairedDensity f t)
      (nhdsWithin (0 : ℝ) (Ioi 0))
      (nhds ((((Real.pi / 2 - a : ℝ) : ℂ) * Complex.I * (kappa : ℂ)))) := by
  have hind := tendsto_intervalIntegral_excisionIndicator_rightUnitArcPoint
    ha.le hapi (by linarith [Real.pi_pos]) S
  have hfixed : ∀ r, 0 < r →
      (∫ t : ℝ in a..Real.pi / 2,
        if ∃ s ∈ S, ‖rightUnitArcPoint t - s‖ ≤ r then 0
        else thetaUnitArcPairedDensity f t) =
      Complex.I * (kappa : ℂ) *
        ((∫ t : ℝ in a..Real.pi / 2,
          if ∃ s ∈ S, ‖rightUnitArcPoint t - s‖ ≤ r then (0 : ℝ) else 1) : ℂ) := by
    intro r hr
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hapi] at ht
    by_cases hex : ∃ s ∈ S, ‖rightUnitArcPoint t - s‖ ≤ r
    · simp [hex]
    · simp only [ite_eq_right hex, mul_one]
      have hnotS : rightUnitArcPoint t ∉ S := fun hs ↦
        hex ⟨_, hs, by rw [sub_self, norm_zero]; exact hr.le⟩
      have hFne : thetaComplexRescaledFun f (rightUnitArcPoint t) ≠ 0 := fun hz ↦
        hnotS (hcapture t ht hz)
      have htpos : 0 < t := ha.trans_le ht.1
      have htpi : t < Real.pi := ht.2.trans_lt (by linarith [Real.pi_pos])
      have him : 0 < (rightUnitArcPoint t).im := by
        simpa [rightUnitArcPoint, Complex.exp_ofReal_mul_I_im] using
          Real.sin_pos_of_pos_of_lt_pi htpos htpi
      let z : UpperHalfPlane := ⟨rightUnitArcPoint t, him⟩
      have hz : thetaRescaledFun f z ≠ 0 := by
        intro hz0
        apply hFne
        rw [← show (z : ℂ) = rightUnitArcPoint t by rfl, thetaComplexRescaledFun_coe]
        exact hz0
      have hpair := paired_unitArc_logDeriv_density f
        (hphase.symm ▸ Complex.exp_ne_zero _) z hz
      change thetaUnitArcPairedDensity f t = _
      dsimp only [thetaUnitArcPairedDensity]
      change logDeriv (thetaComplexRescaledFun f) (-(z : ℂ)⁻¹) *
          (Complex.I * (z : ℂ)⁻¹) -
        logDeriv (thetaComplexRescaledFun f) (z : ℂ) *
          (Complex.I * (z : ℂ)) = _
      exact hpair
  have hcoe := (Complex.continuous_ofReal.tendsto _).comp hind
  have hindC : Tendsto (fun r ↦ ∫ t : ℝ in a..Real.pi / 2,
      if ∃ s ∈ S, ‖rightUnitArcPoint t - s‖ ≤ r then (0 : ℂ) else 1)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (((Real.pi / 2 - a : ℝ) : ℂ))) := by
    refine hcoe.congr' (Eventually.of_forall fun r ↦ ?_)
    simp only [Function.comp_apply]
    let q : ℝ → ℝ := fun t ↦
      if ∃ s ∈ S, ‖rightUnitArcPoint t - s‖ ≤ r then 0 else 1
    calc
      _ = ∫ t : ℝ in a..Real.pi / 2, (q t : ℂ) :=
        (intervalIntegral.integral_ofReal (f := q)).symm
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro t _
        simp only [q]
        split <;> rfl
  have hmul := hindC.const_mul (Complex.I * (kappa : ℂ))
  have htarget : Tendsto (fun r ↦ Complex.I * (kappa : ℂ) *
      (∫ t : ℝ in a..Real.pi / 2,
        if ∃ s ∈ S, ‖rightUnitArcPoint t - s‖ ≤ r then (0 : ℂ) else 1))
      (nhdsWithin (0 : ℝ) (Ioi 0))
      (nhds ((((Real.pi / 2 - a : ℝ) : ℂ) * Complex.I * (kappa : ℂ)))) := by
    convert hmul using 1 <;> push_cast <;> ring
  refine htarget.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  exact (hfixed r hr).symm

/-! ## The synchronized six-piece evaluation -/

private theorem hasCauchyPVWith_thetaBoundary_logDeriv_eq_orders_of_scalar_evaluations
    {kappa theta delta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta))
    (d : ThetaBoundaryArgumentPrincipleData f hf)
    (htop :
      (∫ t : ℝ in 1..2,
        logDeriv (thetaComplexRescaledFun f) (thetaBoundarySegment2 d.H t) *
          deriv (thetaBoundarySegment2 d.H) t) =
        -2 * Real.pi * Complex.I * (thetaInfinityOrder f hf : ℂ))
    (hcusp :
      -(∫ x : ℝ in -(1 / 2 : ℝ)..(1 / 2 : ℝ),
          logDeriv (fun w : ℂ ↦ thetaComplexRescaledFun f (1 - w⁻¹))
            ((x : ℂ) + (d.B : ℂ) * Complex.I)) +
        (∫ t : ℝ in thetaCuspCutAngle d.B..Real.pi / 2,
          thetaUnitArcPairedDensity f t) =
      -2 * Real.pi * Complex.I * (thetaCuspOneOrder f delta : ℂ) +
        (Real.pi : ℂ) * Complex.I * (kappa : ℂ) / 2) :
    ∃ S : Finset ℂ,
      TauCeti.Contour.HasCauchyPVWith (thetaBoundary d.B d.H) 0 6
        (logDeriv (thetaComplexRescaledFun f)) S
        (-2 * Real.pi * Complex.I *
            ((thetaInfinityOrder f hf : ℂ) + (thetaCuspOneOrder f delta : ℂ)) +
          (Real.pi : ℂ) * Complex.I * (kappa : ℂ) / 2) := by
  classical
  let S : Finset ℂ := d.zeros ∪ d.zeros.image thetaPVReflection
  have hzeros : ∀ z ∈ d.zeros, z ∈ S := by
    intro z hz
    exact Finset.mem_union_left _ hz
  have hrefl : ∀ z ∈ S, thetaPVReflection z ∈ S := by
    intro z hz
    exact mem_union_image_thetaPVReflection d.zeros hz
  let topValue : ℂ :=
    -2 * Real.pi * Complex.I * (thetaInfinityOrder f hf : ℂ)
  let unitValue : ℂ :=
    (((Real.pi / 2 - thetaCuspCutAngle d.B : ℝ) : ℂ) *
      Complex.I * (kappa : ℂ))
  let cuspValue : ℂ :=
    -2 * Real.pi * Complex.I * (thetaCuspOneOrder f delta : ℂ) +
      (Real.pi : ℂ) * Complex.I * (kappa : ℂ) / 2

  have htopNe : ∀ t ∈ Icc (1 : ℝ) 2,
      thetaComplexRescaledFun f (thetaBoundary d.B d.H t) ≠ 0 := by
    intro t ht
    rw [eqOn_thetaBoundarySegment2 d.B d.H ht]
    exact d.ceiling_ne_zero t
  have htopInt := intervalIntegrable_thetaBoundary_logDeriv_of_ne_zero d
    (show (1 : ℝ) ≤ 2 by norm_num)
    (by intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩) htopNe
  have htopBoundary :
      (∫ t : ℝ in 1..2,
        logDeriv (thetaComplexRescaledFun f) (thetaBoundary d.B d.H t) *
          deriv (thetaBoundary d.B d.H) t) = topValue := by
    have hcongr := intervalIntegral_excised_congr_of_eqOn
      (r := (1 : ℝ)) (show (1 : ℝ) ≤ 2 by norm_num)
      (eqOn_thetaBoundarySegment2 d.B d.H)
      (logDeriv (thetaComplexRescaledFun f)) (∅ : Finset ℂ)
    have hcongr' :
        (∫ t : ℝ in 1..2,
          logDeriv (thetaComplexRescaledFun f) (thetaBoundary d.B d.H t) *
            deriv (thetaBoundary d.B d.H) t) =
        ∫ t : ℝ in 1..2,
          logDeriv (thetaComplexRescaledFun f) (thetaBoundarySegment2 d.H t) *
            deriv (thetaBoundarySegment2 d.H) t := by
      simpa using hcongr
    exact hcongr'.trans (by simpa only [topValue] using htop)
  have htopPV : TauCeti.Contour.HasCauchyPVWith
      (thetaBoundary d.B d.H) 1 2 (logDeriv (thetaComplexRescaledFun f)) S topValue := by
    have h := hasCauchyPVWith_thetaBoundary_of_integrable d S
      (show (1 : ℝ) ≤ 2 by norm_num)
      (by intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩) htopInt
    rw [htopBoundary] at h
    exact h

  have hverticalSync : ∀ r : ℝ, ∀ t ∈ Icc (2 : ℝ) 3,
      (∃ s ∈ S, ‖thetaBoundarySegment3 d.B d.H t - s‖ ≤ r) ↔
        ∃ s ∈ S, ‖thetaBoundarySegment1 d.B d.H (3 - t) - s‖ ≤ r := by
    intro r t _ht
    rw [← thetaPVReflection_thetaBoundarySegment3]
    exact (exists_norm_thetaPVReflection_sub_le_iff hrefl _ _).symm
  have hfirstTend : Tendsto (fun r ↦
      thetaBoundaryExcisedIntegral f d.B d.H S r 0 3)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds topValue) := by
    rw [TauCeti.Contour.hasCauchyPVWith_iff] at htopPV
    refine htopPV.2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    have hwhole := intervalIntegrable_excised_thetaBoundary d S hzeros hr
    have h01 := hwhole.mono_set (by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1),
        uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)]
      exact Icc_subset_Icc (by norm_num) (by norm_num))
    have h12 := hwhole.mono_set (by
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2),
        uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)]
      exact Icc_subset_Icc (by norm_num) (by norm_num))
    have h23 := hwhole.mono_set (by
      rw [uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3),
        uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)]
      exact Icc_subset_Icc (by norm_num) (by norm_num))
    have hsplit : thetaBoundaryExcisedIntegral f d.B d.H S r 0 3 =
        thetaBoundaryExcisedIntegral f d.B d.H S r 0 1 +
          thetaBoundaryExcisedIntegral f d.B d.H S r 1 2 +
          thetaBoundaryExcisedIntegral f d.B d.H S r 2 3 := by
      unfold thetaBoundaryExcisedIntegral
      rw [← intervalIntegral.integral_add_adjacent_intervals (h01.trans h12) h23,
        ← intervalIntegral.integral_add_adjacent_intervals h01 h12]
    have h01congr := intervalIntegral_excised_congr_of_eqOn
      (r := r) (show (0 : ℝ) ≤ 1 by norm_num)
      (eqOn_thetaBoundarySegment1 d.B d.H)
      (logDeriv (thetaComplexRescaledFun f)) S
    have h23congr := intervalIntegral_excised_congr_of_eqOn
      (r := r) (show (2 : ℝ) ≤ 3 by norm_num)
      (eqOn_thetaBoundarySegment3 d.B d.H)
      (logDeriv (thetaComplexRescaledFun f)) S
    have hvertical := intervalIntegral_excised_thetaBoundary_verticals_cancel
      f d.hB d.hBH S (hverticalSync r)
    have hcancel :
        thetaBoundaryExcisedIntegral f d.B d.H S r 0 1 +
          thetaBoundaryExcisedIntegral f d.B d.H S r 2 3 = 0 := by
      unfold thetaBoundaryExcisedIntegral
      rw [h01congr, h23congr]
      exact hvertical
    have heq : thetaBoundaryExcisedIntegral f d.B d.H S r 0 3 =
        thetaBoundaryExcisedIntegral f d.B d.H S r 1 2 := by
      rw [hsplit]
      calc
        _ = thetaBoundaryExcisedIntegral f d.B d.H S r 1 2 +
            (thetaBoundaryExcisedIntegral f d.B d.H S r 0 1 +
              thetaBoundaryExcisedIntegral f d.B d.H S r 2 3) := by ring
        _ = _ := by rw [hcancel]; ring
    exact heq.symm
  have hfirstPV : TauCeti.Contour.HasCauchyPVWith
      (thetaBoundary d.B d.H) 0 3 (logDeriv (thetaComplexRescaledFun f)) S topValue :=
    hasCauchyPVWith_thetaBoundary_of_tendsto d S hzeros (by norm_num)
      (by intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩) hfirstTend

  have ha : 0 < thetaCuspCutAngle d.B :=
    thetaCuspCutAngle_pos (by linarith [d.hB])
  have hapi : thetaCuspCutAngle d.B ≤ Real.pi / 2 :=
    thetaCuspCutAngle_le_pi_div_two (by linarith [d.hB])
  have hunitOrd := integral_thetaUnitArcPairedDensity_interval
    f hf hkappa htheta hphase (thetaCuspCutAngle_nonneg (by linarith [d.hB]))
      hapi le_rfl
  have hcapture : ∀ t ∈ Icc (thetaCuspCutAngle d.B) (Real.pi / 2),
      thetaComplexRescaledFun f (rightUnitArcPoint t) = 0 →
        rightUnitArcPoint t ∈ S := by
    intro t ht hz
    apply hzeros
    apply d.closedInteriorZero_mem
    have htpi : t < Real.pi := ht.2.trans_lt (by linarith [Real.pi_pos])
    have him : 0 < (rightUnitArcPoint t).im := by
      simpa [rightUnitArcPoint, Complex.exp_ofReal_mul_I_im] using
        Real.sin_pos_of_pos_of_lt_pi (ha.trans_le ht.1) htpi
    exact ⟨him, (by
      calc
        |(rightUnitArcPoint t).re| ≤ ‖rightUnitArcPoint t‖ := Complex.abs_re_le_norm _
        _ = 1 := by simp [rightUnitArcPoint]), by simp [rightUnitArcPoint], hz⟩
  have hunitDensityTend := tendsto_intervalIntegral_excised_thetaUnitArcPairedDensity
    f hphase ha hapi S hcapture
  have hunitTend : Tendsto (fun r ↦
      thetaBoundaryExcisedIntegral f d.B d.H S r 4 5)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds unitValue) := by
    refine hunitDensityTend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    have hsync : ∀ u ∈ Icc (thetaCuspCutAngle d.B) (Real.pi / 2),
        (∃ s ∈ S, ‖-(rightUnitArcPoint u)⁻¹ - s‖ ≤ r) ↔
          ∃ s ∈ S, ‖rightUnitArcPoint u - s‖ ≤ r := by
      intro u _hu
      rw [← thetaPVReflection_rightUnitArcPoint]
      exact exists_norm_thetaPVReflection_sub_le_iff hrefl _ _
    have hangInt := intervalIntegrable_excised_thetaUnitCircle d S hzeros hr
    have hseg := intervalIntegral_excised_thetaBoundarySegment5_eq_pairedDensity
      f d.hB S hsync hangInt
    have hboundary := intervalIntegral_excised_congr_of_eqOn
      (r := r) (show (4 : ℝ) ≤ 5 by norm_num)
      (eqOn_thetaBoundarySegment5 d.B d.H (by linarith [d.hB]))
      (logDeriv (thetaComplexRescaledFun f)) S
    have hboundary' : thetaBoundaryExcisedIntegral f d.B d.H S r 4 5 =
        ∫ u : ℝ in thetaCuspCutAngle d.B..Real.pi / 2,
          if ∃ s ∈ S, ‖rightUnitArcPoint u - s‖ ≤ r then 0
          else thetaUnitArcPairedDensity f u := by
      unfold thetaBoundaryExcisedIntegral
      exact hboundary.trans hseg
    exact hboundary'.symm
  have hunitPV : TauCeti.Contour.HasCauchyPVWith
      (thetaBoundary d.B d.H) 4 5 (logDeriv (thetaComplexRescaledFun f)) S unitValue :=
    hasCauchyPVWith_thetaBoundary_of_tendsto d S hzeros (by norm_num)
      (by intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩) hunitTend

  have hcusp4Ne : ∀ t ∈ Icc (3 : ℝ) 4,
      thetaComplexRescaledFun f (thetaBoundary d.B d.H t) ≠ 0 := by
    intro t ht
    rw [eqOn_thetaBoundarySegment4 d.B d.H ht]
    exact d.cuspLeft_ne_zero t
  have hcusp6Ne : ∀ t ∈ Icc (5 : ℝ) 6,
      thetaComplexRescaledFun f (thetaBoundary d.B d.H t) ≠ 0 := by
    intro t ht
    rw [eqOn_thetaBoundarySegment6 d.B d.H (by linarith [d.hB]) ht]
    exact d.cuspRight_ne_zero t
  have hcusp4Int := intervalIntegrable_thetaBoundary_logDeriv_of_ne_zero d
    (show (3 : ℝ) ≤ 4 by norm_num)
    (by intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩) hcusp4Ne
  have hcusp6Int := intervalIntegrable_thetaBoundary_logDeriv_of_ne_zero d
    (show (5 : ℝ) ≤ 6 by norm_num)
    (by intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩) hcusp6Ne
  let cusp4Value : ℂ := ∫ t : ℝ in 3..4,
    logDeriv (thetaComplexRescaledFun f) (thetaBoundary d.B d.H t) *
      deriv (thetaBoundary d.B d.H) t
  let cusp6Value : ℂ := ∫ t : ℝ in 5..6,
    logDeriv (thetaComplexRescaledFun f) (thetaBoundary d.B d.H t) *
      deriv (thetaBoundary d.B d.H) t
  have hcusp4PV : TauCeti.Contour.HasCauchyPVWith
      (thetaBoundary d.B d.H) 3 4 (logDeriv (thetaComplexRescaledFun f)) S cusp4Value := by
    exact hasCauchyPVWith_thetaBoundary_of_integrable d S (by norm_num)
      (by intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩) hcusp4Int
  have hcusp6PV : TauCeti.Contour.HasCauchyPVWith
      (thetaBoundary d.B d.H) 5 6 (logDeriv (thetaComplexRescaledFun f)) S cusp6Value := by
    exact hasCauchyPVWith_thetaBoundary_of_integrable d S (by norm_num)
      (by intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩) hcusp6Int
  have hpaperZero : ∀ x : ℝ,
      thetaComplexRescaledFun f (thetaPaperCuspPoint d.B x) ≠ 0 := by
    intro x
    simpa [thetaBoundarySegment6] using d.cuspRight_ne_zero (6 - 2 * x)
  have hcuspSegments := intervalIntegral_thetaBoundary_cusp_segments_eq_neg_centeredPullback
    f (by linarith [d.hB]) hpaperZero
  have hcongr4 := intervalIntegral_excised_congr_of_eqOn
    (r := (1 : ℝ)) (show (3 : ℝ) ≤ 4 by norm_num)
    (eqOn_thetaBoundarySegment4 d.B d.H)
    (logDeriv (thetaComplexRescaledFun f)) (∅ : Finset ℂ)
  have hcongr6 := intervalIntegral_excised_congr_of_eqOn
    (r := (1 : ℝ)) (show (5 : ℝ) ≤ 6 by norm_num)
    (eqOn_thetaBoundarySegment6 d.B d.H (by linarith [d.hB]))
    (logDeriv (thetaComplexRescaledFun f)) (∅ : Finset ℂ)
  have hcuspBoundary : cusp4Value + cusp6Value =
      -(∫ x : ℝ in -(1 / 2 : ℝ)..(1 / 2 : ℝ),
        logDeriv (fun w : ℂ ↦ thetaComplexRescaledFun f (1 - w⁻¹))
          ((x : ℂ) + (d.B : ℂ) * Complex.I)) := by
    dsimp only [cusp4Value, cusp6Value]
    have hcongr4' :
        (∫ t : ℝ in 3..4,
          logDeriv (thetaComplexRescaledFun f) (thetaBoundary d.B d.H t) *
            deriv (thetaBoundary d.B d.H) t) =
        ∫ t : ℝ in 3..4,
          logDeriv (thetaComplexRescaledFun f) (thetaBoundarySegment4 d.B t) *
            deriv (thetaBoundarySegment4 d.B) t := by simpa using hcongr4
    have hcongr6' :
        (∫ t : ℝ in 5..6,
          logDeriv (thetaComplexRescaledFun f) (thetaBoundary d.B d.H t) *
            deriv (thetaBoundary d.B d.H) t) =
        ∫ t : ℝ in 5..6,
          logDeriv (thetaComplexRescaledFun f) (thetaBoundarySegment6 d.B t) *
            deriv (thetaBoundarySegment6 d.B) t := by simpa using hcongr6
    rw [hcongr4', hcongr6']
    exact hcuspSegments
  have hlowerValue : (cusp4Value + unitValue) + cusp6Value = cuspValue := by
    calc
      (cusp4Value + unitValue) + cusp6Value =
          (cusp4Value + cusp6Value) + unitValue := by ring
      _ = -(∫ x : ℝ in -(1 / 2 : ℝ)..(1 / 2 : ℝ),
            logDeriv (fun w : ℂ ↦ thetaComplexRescaledFun f (1 - w⁻¹))
              ((x : ℂ) + (d.B : ℂ) * Complex.I)) + unitValue := by rw [hcuspBoundary]
      _ = -(∫ x : ℝ in -(1 / 2 : ℝ)..(1 / 2 : ℝ),
            logDeriv (fun w : ℂ ↦ thetaComplexRescaledFun f (1 - w⁻¹))
              ((x : ℂ) + (d.B : ℂ) * Complex.I)) +
          (∫ t : ℝ in thetaCuspCutAngle d.B..Real.pi / 2,
            thetaUnitArcPairedDensity f t) := by
        rw [hunitOrd]
      _ = cuspValue := by simpa only [cuspValue] using hcusp
  have hlowerPV0 := (hcusp4PV.concat hunitPV).concat hcusp6PV
  have hlowerPV : TauCeti.Contour.HasCauchyPVWith
      (thetaBoundary d.B d.H) 3 6 (logDeriv (thetaComplexRescaledFun f)) S cuspValue := by
    rw [hlowerValue] at hlowerPV0
    exact hlowerPV0
  refine ⟨S, ?_⟩
  have hwhole := hfirstPV.concat hlowerPV
  convert hwhole using 1 <;> dsimp only [topValue, cuspValue] <;> ring

/-- Above any prescribed cusp and ceiling thresholds there is a truncation which simultaneously
supports the finite argument-principle package and the exact geometric principal-value evaluation.
The explicit witness set is closed under the reflection pairing the two vertical sides and the two
halves of the unit arc. -/
theorem exists_thetaBoundaryArgumentPrincipleData_hasCauchyPVWith_logDeriv_eq_orders_ge
    {kappa theta delta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta))
    (Bmin Hmin : ℝ) :
    ∃ d : ThetaBoundaryArgumentPrincipleData f hf,
      Bmin ≤ d.B ∧ Hmin ≤ d.H ∧ ∃ S : Finset ℂ,
      TauCeti.Contour.HasCauchyPVWith (thetaBoundary d.B d.H) 0 6
        (logDeriv (thetaComplexRescaledFun f)) S
        (-2 * Real.pi * Complex.I *
            ((thetaInfinityOrder f hf : ℂ) + (thetaCuspOneOrder f delta : ℂ)) +
          (Real.pi : ℂ) * Complex.I * (kappa : ℂ) / 2) := by
  obtain ⟨Rc, hRc, hcusp⟩ :=
    exists_thetaCuspContour_add_unitArc_eq f hf hkappa htheta hphase
  obtain ⟨Ri, hRi, Ai, htop⟩ :=
    exists_intervalIntegral_thetaBoundarySegment2_eq_neg_infinityOrder f hf
  have hcuspRadiusTend : Tendsto thetaCuspOneQRadius atTop (nhds 0) := by
    unfold thetaCuspOneQRadius
    exact Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg
        (by nlinarith [Real.pi_pos] : -2 * Real.pi < 0))
  have hinfinityRadiusTend : Tendsto thetaInfinityQRadius atTop (nhds 0) := by
    unfold thetaInfinityQRadius
    exact Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg
        (by nlinarith [Real.pi_pos] : -Real.pi < 0))
  have hcuspEventually : ∀ᶠ B in atTop, thetaCuspOneQRadius B < Rc :=
    hcuspRadiusTend (Iio_mem_nhds hRc)
  have hinfinityEventually : ∀ᶠ H in atTop, thetaInfinityQRadius H < Ri :=
    hinfinityRadiusTend (Iio_mem_nhds hRi)
  rw [eventually_atTop] at hcuspEventually hinfinityEventually
  obtain ⟨Bc, hBc⟩ := hcuspEventually
  obtain ⟨Hi, hHi⟩ := hinfinityEventually
  obtain ⟨d, hdB, hdH⟩ := exists_thetaBoundaryArgumentPrincipleData_ge
    f hf delta hkappa htheta hphase (max Bc Bmin) (max (max Hi Ai) Hmin)
  have hBcD : Bc ≤ d.B := (le_max_left Bc Bmin).trans hdB
  have hBminD : Bmin ≤ d.B := (le_max_right Bc Bmin).trans hdB
  have hHiD : Hi ≤ d.H :=
    (le_max_left Hi Ai |>.trans (le_max_left (max Hi Ai) Hmin)).trans hdH
  have hAiD : Ai ≤ d.H :=
    (le_max_right Hi Ai |>.trans (le_max_left (max Hi Ai) Hmin)).trans hdH
  have hHminD : Hmin ≤ d.H := (le_max_right (max Hi Ai) Hmin).trans hdH
  have hcuspBound : thetaCuspOneQRadius d.B ≤ Rc := (hBc d.B hBcD).le
  have hinfinityBound : thetaInfinityQRadius d.H ≤ Ri :=
    (hHi d.H hHiD).le
  have htopEval := htop d.H (by linarith [d.hH]) hAiD hinfinityBound
  have hcuspEval := hcusp d.B (by linarith [d.hB]) hcuspBound
  obtain ⟨S, hPV⟩ :=
    hasCauchyPVWith_thetaBoundary_logDeriv_eq_orders_of_scalar_evaluations
      f hf hkappa htheta hphase d htopEval hcuspEval
  exact ⟨d, hBminD, hHminD, S, hPV⟩

/-- There is one truncation which simultaneously supports the finite argument-principle package
and the exact geometric principal-value evaluation. -/
theorem exists_thetaBoundaryArgumentPrincipleData_hasCauchyPVWith_logDeriv_eq_orders
    {kappa theta delta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    ∃ d : ThetaBoundaryArgumentPrincipleData f hf, ∃ S : Finset ℂ,
      TauCeti.Contour.HasCauchyPVWith (thetaBoundary d.B d.H) 0 6
        (logDeriv (thetaComplexRescaledFun f)) S
        (-2 * Real.pi * Complex.I *
            ((thetaInfinityOrder f hf : ℂ) + (thetaCuspOneOrder f delta : ℂ)) +
          (Real.pi : ℂ) * Complex.I * (kappa : ℂ) / 2) := by
  obtain ⟨d, _hdB, _hdH, S, hPV⟩ :=
    exists_thetaBoundaryArgumentPrincipleData_hasCauchyPVWith_logDeriv_eq_orders_ge
      f hf hkappa htheta hphase 0 0
  exact ⟨d, S, hPV⟩

/-- Existential-excision form of the exact geometric evaluation, retaining the same truncation
data used by the generalized argument principle. -/
theorem exists_thetaBoundaryArgumentPrincipleData_hasCauchyPV_logDeriv_eq_orders
    {kappa theta delta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    ∃ d : ThetaBoundaryArgumentPrincipleData f hf,
      TauCeti.Contour.HasCauchyPV (thetaBoundary d.B d.H) 0 6
        (logDeriv (thetaComplexRescaledFun f))
        (-2 * Real.pi * Complex.I *
            ((thetaInfinityOrder f hf : ℂ) + (thetaCuspOneOrder f delta : ℂ)) +
          (Real.pi : ℂ) * Complex.I * (kappa : ℂ) / 2) := by
  obtain ⟨d, S, hPV⟩ :=
    exists_thetaBoundaryArgumentPrincipleData_hasCauchyPVWith_logDeriv_eq_orders
      f hf hkappa htheta hphase
  exact ⟨d, hPV.hasCauchyPV⟩

end

end MeyerProblem.Appendix
