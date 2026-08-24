import MeyerProblem.Appendix.UnitArc

/-!
# Exact cusp contour integrals

This module evaluates the two cusp pieces of the theta-domain logarithmic-derivative contour.
The proof works directly with the local `q`-parameters and the ordinary fundamental theorem of
calculus used by the curve-integral API.
-/

namespace MeyerProblem.Appendix

noncomputable section

open Complex Filter Function MeasureTheory Metric Set
open scoped Interval UpperHalfPlane

/-! ## The width-one cusp circle -/

/-- Radius of the cusp-one local parameter on the horizontal line of height `B`. -/
def thetaCuspOneQRadius (B : ℝ) : ℝ :=
  Real.exp (-2 * Real.pi * B)

/-- A positively oriented period-one horizontal segment in the cusp-one coordinate. -/
def thetaCuspOneHorizontalPath (B : ℝ) :
    Path ((B : ℂ) * Complex.I) (1 + (B : ℂ) * Complex.I) :=
  Path.segment ((B : ℂ) * Complex.I) (1 + (B : ℂ) * Complex.I)

/-- The width-one local parameter carries a cusp-one horizontal period to the standard circle. -/
theorem qParam_one_lineMap_eq_circleMap (B t : ℝ) :
    Function.Periodic.qParam 1
        (AffineMap.lineMap ((B : ℂ) * Complex.I)
          (1 + (B : ℂ) * Complex.I) t) =
      circleMap 0 (thetaCuspOneQRadius B) (2 * Real.pi * t) := by
  rw [AffineMap.lineMap_apply_module]
  simp only [Function.Periodic.qParam, thetaCuspOneQRadius, circleMap,
    zero_add, Complex.ofReal_one, div_one]
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  simp only [Complex.real_smul]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Pullback of a logarithmic derivative through the cusp-one local parameter. -/
theorem curveIntegral_logarithmicDerivativeForm_comp_qParam_one_horizontal
    (A : ℂ → ℂ) (hA : DifferentiableOn ℂ A (ball 0 1))
    {B : ℝ} (hB : 0 < B) :
    (∫ᶜ z in thetaCuspOneHorizontalPath B,
      logarithmicDerivativeForm
        (A ∘ Function.Periodic.qParam 1) z) =
      ∫ᶜ q in positiveCirclePath 0 (thetaCuspOneQRadius B),
        logarithmicDerivativeForm A q := by
  rw [thetaCuspOneHorizontalPath, curveIntegral_segment,
    curveIntegral_eq_intervalIntegral_deriv]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  let a : ℂ := (B : ℂ) * Complex.I
  let b : ℂ := 1 + (B : ℂ) * Complex.I
  let q : ℂ → ℂ := Function.Periodic.qParam 1
  let r : ℝ := thetaCuspOneQRadius B
  have hrpos : 0 < r := Real.exp_pos _
  have hrlt : r < 1 := by
    change Real.exp (-2 * Real.pi * B) < 1
    rw [Real.exp_lt_one_iff]
    have hpos : 0 < 2 * Real.pi * B :=
      mul_pos (mul_pos (show (0 : ℝ) < 2 by norm_num) Real.pi_pos) hB
    convert neg_lt_zero.mpr hpos using 1 <;> ring
  have hext : (positiveCirclePath 0 r).extend =ᶠ[nhds t]
      (q ∘ AffineMap.lineMap a b) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [Path.extend_apply (positiveCirclePath 0 r) ⟨hs.1.le, hs.2.le⟩]
    change circleMap 0 r (2 * Real.pi * s) =
      Function.Periodic.qParam 1 (AffineMap.lineMap a b s)
    exact (qParam_one_lineMap_eq_circleMap B s).symm
  rw [hext.self_of_nhds, hext.deriv_eq]
  have hqmem : q (AffineMap.lineMap a b t) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    change ‖Function.Periodic.qParam 1
      (AffineMap.lineMap ((B : ℂ) * Complex.I)
        (1 + (B : ℂ) * Complex.I) t)‖ < 1
    rw [qParam_one_lineMap_eq_circleMap]
    simp only [circleMap, zero_add]
    change ‖(r : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)‖ < 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hrlt
  have hAdiff : DifferentiableAt ℂ A (q (AffineMap.lineMap a b t)) :=
    (hA _ hqmem).differentiableAt (isOpen_ball.mem_nhds hqmem)
  have hqdiff : DifferentiableAt ℂ q (AffineMap.lineMap a b t) :=
    Function.Periodic.differentiable_qParam.differentiableAt
  have hqlineDeriv : deriv (q ∘ AffineMap.lineMap a b) t =
      (b - a) • deriv q (AffineMap.lineMap a b t) := by
    exact (hqdiff.hasDerivAt.scomp t AffineMap.hasDerivAt_lineMap).deriv
  change logDeriv (A ∘ q) (AffineMap.lineMap a b t) * (b - a) =
    logDeriv A (q (AffineMap.lineMap a b t)) *
      deriv (q ∘ AffineMap.lineMap a b) t
  rw [logDeriv_comp hAdiff hqdiff, hqlineDeriv]
  simp only [smul_eq_mul]
  ring

/-- The analytic cusp-one function has order equal to the named leading index. -/
theorem analyticOrderAt_thetaCuspOneCuspFunction_eq_leadingIndex
    {kappa theta delta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    analyticOrderAt
        (UpperHalfPlane.cuspFunction 1 (thetaCuspOnePeriodicPart f delta)) 0 =
      thetaCuspOneLeadingIndex f delta := by
  apply analyticOrderAt_cuspFunction_eq_qExpansion_order
    (analyticAt_cuspFunction_thetaCuspOnePeriodicPart
      f delta hkappa htheta hphase)
  exact thetaCuspOneQExpansion_order_eq
    f hf delta hkappa htheta hphase

/-- Exact cusp-one integral for the periodic factor on every sufficiently high horizontal
period. -/
theorem exists_curveIntegral_thetaCuspOneCuspFunction_horizontal_eq_leadingIndex
    {kappa theta delta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    ∃ R > 0, ∀ B, 0 < B → thetaCuspOneQRadius B ≤ R →
      (∫ᶜ z in thetaCuspOneHorizontalPath B,
        logarithmicDerivativeForm
          (UpperHalfPlane.cuspFunction 1 (thetaCuspOnePeriodicPart f delta) ∘
            Function.Periodic.qParam 1) z) =
        2 * Real.pi * Complex.I *
          (thetaCuspOneLeadingIndex f delta : ℂ) := by
  let A : ℂ → ℂ :=
    UpperHalfPlane.cuspFunction 1 (thetaCuspOnePeriodicPart f delta)
  have hA0 : AnalyticAt ℂ A 0 :=
    analyticAt_cuspFunction_thetaCuspOnePeriodicPart
      f delta hkappa htheta hphase
  have horder : analyticOrderAt A 0 = thetaCuspOneLeadingIndex f delta :=
    analyticOrderAt_thetaCuspOneCuspFunction_eq_leadingIndex
      f hf hkappa htheta hphase
  have hAdiff : DifferentiableOn ℂ A (ball 0 1) :=
    UpperHalfPlane.differentiableOn_cuspFunction_ball one_pos
      (thetaCuspOnePeriodicPart_periodic f delta hphase)
      (mdifferentiable_thetaCuspOnePeriodicPart f delta)
      (isBoundedAtImInfty_thetaCuspOnePeriodicPart
        f delta hkappa htheta hphase)
  obtain ⟨R, hR, hcircle⟩ :=
    exists_curveIntegral_logarithmicDerivativeForm_positiveCirclePath_eq_analyticOrder
      hA0 horder
  refine ⟨R, hR, fun B hB hBR ↦ ?_⟩
  rw [curveIntegral_logarithmicDerivativeForm_comp_qParam_one_horizontal A hAdiff hB]
  exact hcircle (thetaCuspOneQRadius B) (Real.exp_pos _) hBR

/-! ## Fractional exponent and raw pullback -/

/-- The holomorphic cusp-one model: fractional exponential times the analytic periodic factor. -/
def thetaCuspOneHolomorphicModel
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (delta : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      thetaCuspOneExponent kappa theta delta * z) *
    UpperHalfPlane.cuspFunction 1 (thetaCuspOnePeriodicPart f delta)
      (Function.Periodic.qParam 1 z)

/-- On the upper half-plane the holomorphic cusp model is exactly the branch-corrected scaled
form. -/
theorem thetaCuspOneHolomorphicModel_coe
    {kappa theta delta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta))
    (z : UpperHalfPlane) :
    thetaCuspOneHolomorphicModel f delta (z : ℂ) =
      thetaCuspOneScaledFun f z := by
  have hcusp := UpperHalfPlane.eq_cuspFunction z one_ne_zero
    (thetaCuspOnePeriodicPart_periodic f delta hphase)
  rw [thetaCuspOneHolomorphicModel, hcusp]
  rw [thetaCuspOnePeriodicPart_apply]
  rw [← mul_assoc, ← Complex.exp_add]
  convert one_mul (thetaCuspOneScaledFun f z) using 1
  rw [← Complex.exp_zero]
  congr 1
  ring

/-- The cusp-one holomorphic model is complex differentiable throughout the upper half-plane. -/
theorem differentiableAt_thetaCuspOneHolomorphicModel
    {kappa theta delta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta))
    {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (thetaCuspOneHolomorphicModel f delta) z := by
  let A : ℂ → ℂ :=
    UpperHalfPlane.cuspFunction 1 (thetaCuspOnePeriodicPart f delta)
  let q : ℂ → ℂ := Function.Periodic.qParam 1
  have hqmem : q z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    exact Function.Periodic.norm_qParam_lt_one one_pos hz
  have hAdiff : DifferentiableAt ℂ A (q z) :=
    (UpperHalfPlane.differentiableOn_cuspFunction_ball one_pos
      (thetaCuspOnePeriodicPart_periodic f delta hphase)
      (mdifferentiable_thetaCuspOnePeriodicPart f delta)
      (isBoundedAtImInfty_thetaCuspOnePeriodicPart
        f delta hkappa htheta hphase) _ hqmem).differentiableAt
        (isOpen_ball.mem_nhds hqmem)
  change DifferentiableAt ℂ
    (fun w ↦ Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        thetaCuspOneExponent kappa theta delta * w) * A (q w)) z
  have hE : DifferentiableAt ℂ
      (fun w ↦ Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        thetaCuspOneExponent kappa theta delta * w)) z := by fun_prop
  exact hE.mul (hAdiff.comp z
    Function.Periodic.differentiable_qParam.differentiableAt)

/-- The logarithmic derivative of the cusp-one model is genuinely period one.  The constant
quasi-period multiplier disappears after logarithmic differentiation. -/
theorem logDeriv_thetaCuspOneHolomorphicModel_add_one
    {kappa theta delta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta))
    {z : ℂ} (hz : 0 < z.im) :
    logDeriv (thetaCuspOneHolomorphicModel f delta) (z + 1) =
      logDeriv (thetaCuspOneHolomorphicModel f delta) z := by
  let a : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    thetaCuspOneExponent kappa theta delta)
  have heq : (fun w : ℂ ↦ thetaCuspOneHolomorphicModel f delta (w + 1)) =ᶠ[nhds z]
      (fun w : ℂ ↦ a * thetaCuspOneHolomorphicModel f delta w) := by
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with w hw
    let uw : UpperHalfPlane := ⟨w, hw⟩
    let uw1 : UpperHalfPlane := (1 : ℝ) +ᵥ uw
    have hcoe : (uw1 : ℂ) = w + 1 := by
      simp only [uw1, UpperHalfPlane.coe_vadd]
      push_cast
      ring
    rw [← hcoe, thetaCuspOneHolomorphicModel_coe f hphase uw1,
      thetaCuspOneScaledFun_translate_one]
    rw [thetaCuspOneMultiplier_eq_exp_exponent kappa theta delta epsilon hphase]
    rw [← thetaCuspOneHolomorphicModel_coe f hphase uw]
  have hlog := (logDeriv_congr_nhds heq).self_of_nhds
  have hshift :
      logDeriv (fun w : ℂ ↦ thetaCuspOneHolomorphicModel f delta (w + 1)) z =
        logDeriv (thetaCuspOneHolomorphicModel f delta) (z + 1) := by
    rw [show (fun w : ℂ ↦ thetaCuspOneHolomorphicModel f delta (w + 1)) =
      thetaCuspOneHolomorphicModel f delta ∘ (fun w : ℂ ↦ w + 1) by rfl]
    rw [logDeriv_comp (x := z) (differentiableAt_thetaCuspOneHolomorphicModel
      f hkappa htheta hphase (by simpa using hz)) (by fun_prop)]
    simp
  rw [hshift] at hlog
  rw [logDeriv_const_mul z a (Complex.exp_ne_zero _)] at hlog
  exact hlog

/-! ## The paper cusp chart -/

/-- The paper scaling representative acts by `w ↦ 1 - w⁻¹`. -/
theorem sigmaOnePaper_apply (z : UpperHalfPlane) :
    ((sigmaOnePaper • z : UpperHalfPlane) : ℂ) = 1 - (z : ℂ)⁻¹ := by
  rw [sigmaOnePaper_smul, sigmaOne_apply, UpperHalfPlane.coe_vadd]
  push_cast
  field_simp [z.ne_zero]
  ring

/-- The raw theta function in the paper cusp chart is the holomorphic model times the selected
weight factor. -/
theorem thetaRescaledFun_sigmaOnePaper_eq_exp_LogH_mul_model
    {kappa theta delta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta))
    (z : UpperHalfPlane) :
    thetaRescaledFun f (sigmaOnePaper • z) =
      Complex.exp ((kappa : ℂ) * Eta.LogH z) *
        thetaCuspOneHolomorphicModel f delta
          (((-1 : ℝ) +ᵥ z : UpperHalfPlane) : ℂ) := by
  have hpaper := thetaCuspOnePaperScaledFun_eq f z
  rw [thetaCuspOnePaperScaledFun] at hpaper
  rw [← thetaCuspOneHolomorphicModel_coe f hphase ((-1 : ℝ) +ᵥ z)] at hpaper
  have hcancel : Complex.exp ((kappa : ℂ) * Eta.LogH z) *
      Complex.exp (-(kappa : ℂ) * Eta.LogH z) = 1 := by
    rw [← Complex.exp_add]
    convert Complex.exp_zero
    ring
  calc
    thetaRescaledFun f (sigmaOnePaper • z) =
        1 * thetaRescaledFun f (sigmaOnePaper • z) := by rw [one_mul]
    _ = (Complex.exp ((kappa : ℂ) * Eta.LogH z) *
          Complex.exp (-(kappa : ℂ) * Eta.LogH z)) *
            thetaRescaledFun f (sigmaOnePaper • z) := by rw [hcancel]
    _ = Complex.exp ((kappa : ℂ) * Eta.LogH z) *
        (Complex.exp (-(kappa : ℂ) * Eta.LogH z) *
          thetaRescaledFun f (sigmaOnePaper • z)) := by ring
    _ = _ := by rw [hpaper]

/-- Logarithmic differentiation in the paper cusp chart.  The derivative splits into the
weight term `kappa / w` and the period-one holomorphic model. -/
theorem logDeriv_thetaRescaledFun_comp_sigmaOnePaper
    {kappa theta delta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta))
    {z : ℂ} (hz : 0 < z.im)
    (hmodel : thetaCuspOneHolomorphicModel f delta (z - 1) ≠ 0) :
    logDeriv (fun w : ℂ ↦ thetaComplexRescaledFun f (1 - w⁻¹)) z =
      (kappa : ℂ) * z⁻¹ +
        logDeriv (thetaCuspOneHolomorphicModel f delta) (z - 1) := by
  let E : ℂ → ℂ := fun w ↦ Complex.exp ((kappa : ℂ) * Complex.log w)
  let M : ℂ → ℂ := fun w ↦ thetaCuspOneHolomorphicModel f delta (w - 1)
  have heq : (fun w : ℂ ↦ thetaComplexRescaledFun f (1 - w⁻¹)) =ᶠ[nhds z]
      (fun w ↦ E w * M w) := by
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with w hw
    let uw : UpperHalfPlane := ⟨w, hw⟩
    rw [show thetaComplexRescaledFun f (1 - w⁻¹) =
      thetaRescaledFun f (sigmaOnePaper • uw) by
        calc
          thetaComplexRescaledFun f (1 - w⁻¹) =
              thetaComplexRescaledFun f ((sigmaOnePaper • uw : UpperHalfPlane) : ℂ) := by
                rw [sigmaOnePaper_apply]
          _ = thetaRescaledFun f (sigmaOnePaper • uw) :=
            thetaComplexRescaledFun_coe f _]
    rw [thetaRescaledFun_sigmaOnePaper_eq_exp_LogH_mul_model f hphase uw]
    change _ = E w * M w
    congr 2
    simp only [UpperHalfPlane.coe_vadd]
    push_cast
    ring
  have hEdiff : DifferentiableAt ℂ E z := by
    dsimp only [E]
    exact (Complex.hasDerivAt_log (by
      exact Or.inr hz.ne')).const_mul (kappa : ℂ) |>.cexp.differentiableAt
  have hEne : E z ≠ 0 := Complex.exp_ne_zero _
  have hMdiff : DifferentiableAt ℂ M z := by
    dsimp only [M]
    exact (differentiableAt_thetaCuspOneHolomorphicModel
      f hkappa htheta hphase (by simpa using hz)).comp z (by fun_prop)
  have hlog := (logDeriv_congr_nhds heq).self_of_nhds
  have hmul := logDeriv_mul (f := E) (g := M) z hEne hmodel hEdiff hMdiff
  change logDeriv (fun w : ℂ ↦ E w * M w) z = _ at hmul
  rw [hmul] at hlog
  have hElog : logDeriv E z = (kappa : ℂ) * z⁻¹ := by
    have hder := ((Complex.hasDerivAt_log (Or.inr hz.ne')).const_mul
      (kappa : ℂ)).cexp
    rw [logDeriv_apply, show deriv E z =
      E z * ((kappa : ℂ) * z⁻¹) by exact hder.deriv]
    field_simp [hEne]
  have hMlog : logDeriv M z =
      logDeriv (thetaCuspOneHolomorphicModel f delta) (z - 1) := by
    rw [show M = thetaCuspOneHolomorphicModel f delta ∘ (fun w : ℂ ↦ w - 1) by rfl]
    rw [logDeriv_comp
      (differentiableAt_thetaCuspOneHolomorphicModel
        f hkappa htheta hphase (by simpa using hz)) (by fun_prop)]
    simp
  rw [hElog] at hlog
  rw [hMlog] at hlog
  exact hlog

/-! ## The elementary branch integral -/

private theorem inv_real_add_imaginary (x B : ℝ) (hB : B ≠ 0) :
    ((x : ℂ) + (B : ℂ) * Complex.I)⁻¹ =
      ((x / (x ^ 2 + B ^ 2) : ℝ) : ℂ) -
        Complex.I * ((B / (x ^ 2 + B ^ 2) : ℝ) : ℂ) := by
  have hz : (x : ℂ) + (B : ℂ) * Complex.I ≠ 0 := by
    intro hzero
    have him := congrArg Complex.im hzero
    simp [hB] at him
  have hden : x ^ 2 + B ^ 2 ≠ 0 := by positivity
  apply (mul_eq_one_iff_inv_eq₀ hz).mp
  push_cast
  field_simp [hden]
  rw [show ((x : ℂ) + (B : ℂ) * Complex.I) *
      ((x : ℂ) - (B : ℂ) * Complex.I) =
      ((x ^ 2 + B ^ 2 : ℝ) : ℂ) by
    apply Complex.ext <;> norm_cast <;>
      simp [Complex.mul_re, Complex.mul_im] <;> ring]
  convert div_self (show ((x ^ 2 + B ^ 2 : ℝ) : ℂ) ≠ 0 by exact_mod_cast hden) using 1
  norm_num

private theorem intervalIntegral_odd_cusp_branch (B : ℝ) (hB : B ≠ 0) :
    (∫ x : ℝ in -(1 / 2 : ℝ)..(1 / 2 : ℝ), x / (x ^ 2 + B ^ 2)) = 0 := by
  let g : ℝ → ℝ := fun x ↦ x / (x ^ 2 + B ^ 2)
  have hgcont : Continuous g := by
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro x hzero
    have : 0 < x ^ 2 + B ^ 2 := by positivity
    linarith
  have hsub := intervalIntegral.integral_comp_neg
    (f := g) (a := -(1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
  have hleft :
      (∫ x : ℝ in -(1 / 2 : ℝ)..(1 / 2 : ℝ), g (-x)) =
        -(∫ x : ℝ in -(1 / 2 : ℝ)..(1 / 2 : ℝ), g x) := by
    calc
      (∫ x : ℝ in -(1 / 2 : ℝ)..(1 / 2 : ℝ), g (-x)) =
          ∫ x : ℝ in -(1 / 2 : ℝ)..(1 / 2 : ℝ), -g x := by
            apply intervalIntegral.integral_congr
            intro x _
            dsimp only [g]
            ring
      _ = _ := intervalIntegral.integral_neg
  rw [hleft] at hsub
  simp only [neg_neg] at hsub
  have : (∫ x : ℝ in -(1 / 2 : ℝ)..(1 / 2 : ℝ), g x) = 0 := by linarith
  exact this

/-- The exact logarithmic branch contribution on the centered cusp-one horocycle. -/
theorem intervalIntegral_inv_centered_cusp_horizontal
    {B : ℝ} (hB : 0 < B) :
    (∫ x : ℝ in -(1 / 2 : ℝ)..(1 / 2 : ℝ),
      (((x : ℂ) + (B : ℂ) * Complex.I)⁻¹)) =
      -2 * Complex.I * Real.arctan (1 / (2 * B)) := by
  have hden : ∀ x : ℝ, x ^ 2 + B ^ 2 ≠ 0 := fun x ↦ by positivity
  have hreal : Continuous (fun x : ℝ ↦ x / (x ^ 2 + B ^ 2)) :=
    continuous_id.div₀ (by fun_prop) hden
  have himag : Continuous (fun x : ℝ ↦ B / (x ^ 2 + B ^ 2)) :=
    continuous_const.div₀ (by fun_prop) hden
  have himagIntegral :
      (∫ x : ℝ in -(1 / 2 : ℝ)..(1 / 2 : ℝ), B / (x ^ 2 + B ^ 2)) =
        2 * Real.arctan (1 / (2 * B)) := by
    rw [intervalIntegral.integral_congr (fun x _ ↦ by rw [add_comm (x ^ 2)])]
    rw [integral_div_sq_add_sq]
    have hhalf : (1 / 2 : ℝ) / B = 1 / (2 * B) := by field_simp
    rw [hhalf, show -(1 / 2 : ℝ) / B = -(1 / (2 * B)) by rw [neg_div, hhalf],
      Real.arctan_neg]
    ring
  have hrealInt : IntervalIntegrable
      (fun x : ℝ ↦ ((x / (x ^ 2 + B ^ 2) : ℝ) : ℂ)) volume
      (-(1 / 2 : ℝ)) (1 / 2 : ℝ) :=
    (Complex.continuous_ofReal.comp hreal).intervalIntegrable _ _
  have himagInt : IntervalIntegrable
      (fun x : ℝ ↦ Complex.I * ((B / (x ^ 2 + B ^ 2) : ℝ) : ℂ)) volume
      (-(1 / 2 : ℝ)) (1 / 2 : ℝ) :=
    (continuous_const.mul
      (Complex.continuous_ofReal.comp himag)).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr
    (fun x _ ↦ inv_real_add_imaginary x B hB.ne')]
  rw [intervalIntegral.integral_sub hrealInt himagInt]
  rw [intervalIntegral.integral_ofReal,
    intervalIntegral_odd_cusp_branch B hB.ne',
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal,
    himagIntegral]
  simp
  ring

/-- Angular endpoint of the unit arc cut by the height-`B` cusp-one horocycle. -/
def thetaCuspCutAngle (B : ℝ) : ℝ :=
  2 * Real.arctan (1 / (2 * B))

theorem thetaCuspCutAngle_nonneg {B : ℝ} (hB : 0 < B) :
    0 ≤ thetaCuspCutAngle B := by
  unfold thetaCuspCutAngle
  exact mul_nonneg (by norm_num) (Real.arctan_nonneg.mpr (by positivity))

theorem thetaCuspCutAngle_le_pi_div_two {B : ℝ} (hB : 1 / 2 ≤ B) :
    thetaCuspCutAngle B ≤ Real.pi / 2 := by
  have hBpos : 0 < B := lt_of_lt_of_le (by norm_num) hB
  have hq : 1 / (2 * B) ≤ (1 : ℝ) := by
    rw [div_le_one (by positivity : 0 < 2 * B)]
    linarith
  have hatan := Real.arctan_strictMono.monotone hq
  rw [Real.arctan_one] at hatan
  unfold thetaCuspCutAngle
  linarith

/-- The right endpoint of the centered cusp-one horocycle lies on the unit circle at the
angle `thetaCuspCutAngle B`. -/
theorem thetaPaperCusp_right_endpoint {B : ℝ} (hB : 0 < B) :
    1 - (((1 / 2 : ℝ) : ℂ) + (B : ℂ) * Complex.I)⁻¹ =
      rightUnitArcPoint (thetaCuspCutAngle B) := by
  unfold rightUnitArcPoint thetaCuspCutAngle
  rw [Complex.exp_ofReal_mul_I]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.one_re, Complex.inv_re, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, add_zero, zero_mul, mul_one, sub_zero,
      Complex.normSq_apply]
    simp only [Complex.add_im, Real.cos_two_mul, Real.cos_arctan]
    norm_num
    have hden : 0 < 2 * B := by positivity
    have hsqrt : Real.sqrt (1 + (1 / (2 * B)) ^ 2) ≠ 0 := by positivity
    have hq : B⁻¹ * (1 / 2 : ℝ) = 1 / (2 * B) := by
      field_simp
    rw [hq, Real.sq_sqrt (show 0 ≤ 1 + (1 / (2 * B)) ^ 2 by positivity)]
    field_simp
    ring
  · simp only [Complex.sub_im, Complex.one_im, Complex.inv_im, Complex.add_im,
      Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.I_re, zero_mul, mul_one, add_zero, Complex.normSq_apply]
    simp only [Complex.add_re]
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    norm_num
    have hden : 0 < 2 * B := by positivity
    have hsqrt : Real.sqrt (1 + (1 / (2 * B)) ^ 2) ≠ 0 := by positivity
    have hq : B⁻¹ * (1 / 2 : ℝ) = 1 / (2 * B) := by
      field_simp
    rw [hq]
    rw [show 2 * (1 / (2 * B) / Real.sqrt (1 + (1 / (2 * B)) ^ 2)) *
        (Real.sqrt (1 + (1 / (2 * B)) ^ 2))⁻¹ =
      2 * (1 / (2 * B)) *
        (Real.sqrt (1 + (1 / (2 * B)) ^ 2) ^ 2)⁻¹ by
          simp only [div_eq_mul_inv, pow_two]
          ring]
    rw [Real.sq_sqrt (show 0 ≤ 1 + (1 / (2 * B)) ^ 2 by positivity)]
    field_simp
    ring

/-- The translated left endpoint of the centered cusp-one horocycle is the inversion-paired
point on the left half of the unit circle. -/
theorem thetaPaperCusp_left_endpoint {B : ℝ} (hB : 0 < B) :
    1 - ((-(1 / 2 : ℝ) : ℂ) + (B : ℂ) * Complex.I)⁻¹ - 2 =
      -(rightUnitArcPoint (thetaCuspCutAngle B))⁻¹ := by
  have hright := thetaPaperCusp_right_endpoint hB
  rw [← hright]
  let a : ℂ := ((1 / 2 : ℝ) : ℂ) + (B : ℂ) * Complex.I
  let m : ℂ := (-(1 / 2 : ℝ) : ℂ) + (B : ℂ) * Complex.I
  change 1 - m⁻¹ - 2 = -(1 - a⁻¹)⁻¹
  have ha : a ≠ 0 := by
    intro h
    have him : B = 0 := by simpa [a] using congrArg Complex.im h
    exact hB.ne' him
  have hm : m ≠ 0 := by
    intro h
    have him : B = 0 := by simpa [m] using congrArg Complex.im h
    exact hB.ne' him
  have ham : a - 1 = m := by
    simp [a, m]
    norm_num
    ring
  have hleft : 1 - m⁻¹ - 2 = -a * m⁻¹ := by
    apply mul_right_cancel₀ hm
    rw [mul_assoc, inv_mul_cancel₀ hm, mul_one]
    rw [sub_mul, sub_mul, inv_mul_cancel₀ hm]
    rw [← ham]
    ring
  have hone : 1 - a⁻¹ = (a - 1) * a⁻¹ := by
    rw [sub_mul, mul_inv_cancel₀ ha, one_mul]
  rw [hleft, hone, mul_inv_rev, inv_inv, ham]
  ring

private theorem intervalIntegral_period_one_centered
    (g : ℝ → ℂ) (hper : ∀ x, g (x + 1) = g x)
    (hneg : IntervalIntegrable g volume (-(1 / 2 : ℝ)) 0)
    (hmid : IntervalIntegrable g volume 0 (1 / 2 : ℝ))
    (hpos : IntervalIntegrable g volume (1 / 2 : ℝ) 1) :
    (∫ x : ℝ in -(1 / 2 : ℝ)..(1 / 2 : ℝ), g x) =
      ∫ x : ℝ in 0..1, g x := by
  have hshift :
      (∫ x : ℝ in -(1 / 2 : ℝ)..0, g x) =
        ∫ x : ℝ in (1 / 2 : ℝ)..1, g x := by
    calc
      (∫ x : ℝ in -(1 / 2 : ℝ)..0, g x) =
          ∫ x : ℝ in -(1 / 2 : ℝ)..0, g (x + 1) := by
            apply intervalIntegral.integral_congr
            intro x _
            exact (hper x).symm
      _ = _ := by
        convert intervalIntegral.integral_comp_add_right
          (a := -(1 / 2 : ℝ)) (b := 0) g 1 using 1 <;> norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals hneg hmid,
    hshift]
  rw [add_comm, intervalIntegral.integral_add_adjacent_intervals hmid hpos]

private theorem intervalIntegrable_logDeriv_cuspOneModel_horizontal
    {kappa theta delta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta))
    {B a b : ℝ} (hB : 0 < B)
    (hne : ∀ x ∈ uIcc a b,
      thetaCuspOneHolomorphicModel f delta
        ((x : ℂ) + (B : ℂ) * Complex.I) ≠ 0) :
    IntervalIntegrable
      (fun x : ℝ ↦ logDeriv (thetaCuspOneHolomorphicModel f delta)
        ((x : ℂ) + (B : ℂ) * Complex.I)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  have hz : 0 < ((x : ℂ) + (B : ℂ) * Complex.I).im := by simpa using hB
  let A : ℂ → ℂ :=
    UpperHalfPlane.cuspFunction 1 (thetaCuspOnePeriodicPart f delta)
  let q : ℂ → ℂ := Function.Periodic.qParam 1
  have hqmem : q ((x : ℂ) + (B : ℂ) * Complex.I) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    exact Function.Periodic.norm_qParam_lt_one one_pos hz
  have hAanalytic : AnalyticAt ℂ A (q ((x : ℂ) + (B : ℂ) * Complex.I)) :=
    (UpperHalfPlane.differentiableOn_cuspFunction_ball one_pos
      (thetaCuspOnePeriodicPart_periodic f delta hphase)
      (mdifferentiable_thetaCuspOnePeriodicPart f delta)
      (isBoundedAtImInfty_thetaCuspOnePeriodicPart
        f delta hkappa htheta hphase)).analyticAt (isOpen_ball.mem_nhds hqmem)
  have hqanalytic : AnalyticAt ℂ q ((x : ℂ) + (B : ℂ) * Complex.I) := by
    dsimp only [q]
    unfold Function.Periodic.qParam
    fun_prop
  have hmodel : AnalyticAt ℂ (thetaCuspOneHolomorphicModel f delta)
      ((x : ℂ) + (B : ℂ) * Complex.I) := by
    change AnalyticAt ℂ
      (fun w ↦ Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        thetaCuspOneExponent kappa theta delta * w) * A (q w))
      ((x : ℂ) + (B : ℂ) * Complex.I)
    have hEanalytic : AnalyticAt ℂ
        (fun w ↦ Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          thetaCuspOneExponent kappa theta delta * w))
        ((x : ℂ) + (B : ℂ) * Complex.I) := by fun_prop
    exact hEanalytic.mul (hAanalytic.comp hqanalytic)
  have hlog : AnalyticAt ℂ (logDeriv (thetaCuspOneHolomorphicModel f delta))
      ((x : ℂ) + (B : ℂ) * Complex.I) := by
    change AnalyticAt ℂ
      (deriv (thetaCuspOneHolomorphicModel f delta) /
        thetaCuspOneHolomorphicModel f delta)
      ((x : ℂ) + (B : ℂ) * Complex.I)
    exact hmodel.deriv.div hmodel (hne x hx)
  have hline : Continuous
      (fun t : ℝ ↦ (t : ℂ) + (B : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  change ContinuousWithinAt
    (logDeriv (thetaCuspOneHolomorphicModel f delta) ∘
      fun t : ℝ ↦ (t : ℂ) + (B : ℂ) * Complex.I) (uIcc a b) x
  exact (hlog.continuousAt.comp (x := x) hline.continuousAt).continuousWithinAt

/-- Away from the periodic-factor zeros, logarithmic differentiation separates the fractional
cusp exponent from the analytic factor. -/
theorem logDeriv_thetaCuspOneHolomorphicModel
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (delta : ℝ)
    {z : ℂ}
    (hA : DifferentiableAt ℂ
      (UpperHalfPlane.cuspFunction 1 (thetaCuspOnePeriodicPart f delta))
        (Function.Periodic.qParam 1 z))
    (hAne : UpperHalfPlane.cuspFunction 1 (thetaCuspOnePeriodicPart f delta)
      (Function.Periodic.qParam 1 z) ≠ 0) :
    logDeriv (thetaCuspOneHolomorphicModel f delta) z =
      2 * (Real.pi : ℂ) * Complex.I *
          thetaCuspOneExponent kappa theta delta +
        logDeriv
          (UpperHalfPlane.cuspFunction 1 (thetaCuspOnePeriodicPart f delta) ∘
            Function.Periodic.qParam 1) z := by
  let E : ℂ → ℂ := fun w ↦ Complex.exp
    (2 * (Real.pi : ℂ) * Complex.I *
      thetaCuspOneExponent kappa theta delta * w)
  let A : ℂ → ℂ :=
    UpperHalfPlane.cuspFunction 1 (thetaCuspOnePeriodicPart f delta)
  let q : ℂ → ℂ := Function.Periodic.qParam 1
  have hqdiff : DifferentiableAt ℂ q z :=
    Function.Periodic.differentiable_qParam.differentiableAt
  have hcompdiff : DifferentiableAt ℂ (A ∘ q) z := hA.comp z hqdiff
  have hEne : E z ≠ 0 := Complex.exp_ne_zero _
  change logDeriv (fun w ↦ E w * (A ∘ q) w) z = _
  have hmul := logDeriv_mul (f := E) (g := A ∘ q) z hEne hAne
    (by dsimp only [E]; fun_prop) hcompdiff
  change logDeriv (fun w : ℂ ↦ E w * (A ∘ q) w) z = _ at hmul
  rw [hmul]
  have hE : logDeriv E z = 2 * (Real.pi : ℂ) * Complex.I *
      thetaCuspOneExponent kappa theta delta := by
    change logDeriv
      (Complex.exp ∘ (fun w : ℂ ↦ 2 * (Real.pi : ℂ) * Complex.I *
        thetaCuspOneExponent kappa theta delta * w)) z = _
    rw [logDeriv_comp Complex.differentiableAt_exp (by fun_prop),
      Complex.logDeriv_exp]
    simp
  rw [hE]

/-- The full fractional cusp-one model has horizontal logarithmic-derivative integral
`2*pi*i` times the genuine cusp-one order. -/
theorem exists_curveIntegral_thetaCuspOneHolomorphicModel_horizontal_eq_order
    {kappa theta delta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    ∃ R > 0, ∀ B, 0 < B → thetaCuspOneQRadius B ≤ R →
      (∫ᶜ z in thetaCuspOneHorizontalPath B,
        logarithmicDerivativeForm
          (thetaCuspOneHolomorphicModel f delta) z) =
        2 * Real.pi * Complex.I * (thetaCuspOneOrder f delta : ℂ) := by
  let A : ℂ → ℂ :=
    UpperHalfPlane.cuspFunction 1 (thetaCuspOnePeriodicPart f delta)
  let q : ℂ → ℂ := Function.Periodic.qParam 1
  let C : ℂ := 2 * (Real.pi : ℂ) * Complex.I *
    thetaCuspOneExponent kappa theta delta
  have hA0 : AnalyticAt ℂ A 0 :=
    analyticAt_cuspFunction_thetaCuspOnePeriodicPart
      f delta hkappa htheta hphase
  have horder : analyticOrderAt A 0 = thetaCuspOneLeadingIndex f delta :=
    analyticOrderAt_thetaCuspOneCuspFunction_eq_leadingIndex
      f hf hkappa htheta hphase
  have hAdiff : DifferentiableOn ℂ A (ball 0 1) :=
    UpperHalfPlane.differentiableOn_cuspFunction_ball one_pos
      (thetaCuspOnePeriodicPart_periodic f delta hphase)
      (mdifferentiable_thetaCuspOnePeriodicPart f delta)
      (isBoundedAtImInfty_thetaCuspOnePeriodicPart
        f delta hkappa htheta hphase)
  obtain ⟨Ri, hRi, hint⟩ :=
    exists_curveIntegral_thetaCuspOneCuspFunction_horizontal_eq_leadingIndex
      f hf hkappa htheta hphase
  obtain ⟨Rz, hRz, hzero⟩ :=
    exists_puncturedClosedBall_ne_zero_of_analyticOrder hA0 horder
  refine ⟨min Ri Rz, lt_min hRi hRz, fun B hB hBR ↦ ?_⟩
  have hBRi : thetaCuspOneQRadius B ≤ Ri := hBR.trans (min_le_left _ _)
  have hBRz : thetaCuspOneQRadius B ≤ Rz := hBR.trans (min_le_right _ _)
  have hperiodicIntegral := hint B hB hBRi
  let a : ℂ := (B : ℂ) * Complex.I
  let b : ℂ := 1 + (B : ℂ) * Complex.I
  have hfactorNonzero : ∀ t ∈ Icc (0 : ℝ) 1,
      (A ∘ q) (AffineMap.lineMap a b t) ≠ 0 := by
    intro t ht
    have hqeq : q (AffineMap.lineMap a b t) =
        circleMap 0 (thetaCuspOneQRadius B) (2 * Real.pi * t) := by
      exact qParam_one_lineMap_eq_circleMap B t
    apply hzero
    · rw [dist_pos]
      simpa only [q] using
        (Function.Periodic.qParam_ne_zero
          (h := (1 : ℝ)) (AffineMap.lineMap a b t))
    · rw [hqeq, dist_zero_right, norm_circleMap_zero]
      rw [abs_of_pos (show 0 < thetaCuspOneQRadius B from Real.exp_pos _)]
      exact hBRz
  have hfactorIntegrable : IntervalIntegrable
      (fun t : ℝ ↦ logDeriv (A ∘ q) (AffineMap.lineMap a b t))
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hqmem : q (AffineMap.lineMap a b t) ∈ ball (0 : ℂ) 1 := by
      dsimp only [q, a, b]
      rw [qParam_one_lineMap_eq_circleMap B t]
      rw [mem_ball_zero_iff, norm_circleMap_zero]
      rw [abs_of_pos (show 0 < thetaCuspOneQRadius B from Real.exp_pos _)]
      dsimp only [thetaCuspOneQRadius]
      rw [Real.exp_lt_one_iff]
      have hpos : 0 < 2 * Real.pi * B :=
        mul_pos (mul_pos (show (0 : ℝ) < 2 by norm_num) Real.pi_pos) hB
      convert neg_lt_zero.mpr hpos using 1 <;> ring
    have hAanalytic : AnalyticAt ℂ A (q (AffineMap.lineMap a b t)) :=
      (hAdiff.analyticAt (isOpen_ball.mem_nhds hqmem))
    have hqanalytic : AnalyticAt ℂ q (AffineMap.lineMap a b t) :=
      by
        dsimp only [q]
        unfold Function.Periodic.qParam
        fun_prop
    have hcomp : AnalyticAt ℂ (A ∘ q) (AffineMap.lineMap a b t) :=
      hAanalytic.comp hqanalytic
    have hlog : AnalyticAt ℂ (logDeriv (A ∘ q))
        (AffineMap.lineMap a b t) := by
      change AnalyticAt ℂ (deriv (A ∘ q) / (A ∘ q))
        (AffineMap.lineMap a b t)
      exact hcomp.deriv.div hcomp (hfactorNonzero t ht)
    exact hlog.continuousAt.comp_continuousWithinAt (by fun_prop)
  rw [thetaCuspOneHorizontalPath, curveIntegral_segment]
  have hperiodicIntegral' :
      (∫ t : ℝ in 0..1,
        logDeriv (A ∘ q) (AffineMap.lineMap a b t)) =
        2 * Real.pi * Complex.I *
          (thetaCuspOneLeadingIndex f delta : ℂ) := by
    simpa only [thetaCuspOneHorizontalPath, curveIntegral_segment,
      logarithmicDerivativeForm_apply, a, b,
      show b - a = 1 by dsimp only [a, b]; ring, mul_one, A, q]
      using hperiodicIntegral
  calc
    (∫ t : ℝ in 0..1,
        logarithmicDerivativeForm (thetaCuspOneHolomorphicModel f delta)
          (AffineMap.lineMap ((B : ℂ) * Complex.I)
            (1 + (B : ℂ) * Complex.I) t)
          ((1 + (B : ℂ) * Complex.I) - (B : ℂ) * Complex.I)) =
        ∫ t : ℝ in 0..1,
          (C + logDeriv (A ∘ q) (AffineMap.lineMap a b t)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hqmem : q (AffineMap.lineMap a b t) ∈ ball (0 : ℂ) 1 := by
        dsimp only [q, a, b]
        rw [qParam_one_lineMap_eq_circleMap B t]
        rw [mem_ball_zero_iff, norm_circleMap_zero]
        rw [abs_of_pos (show 0 < thetaCuspOneQRadius B from Real.exp_pos _)]
        dsimp only [thetaCuspOneQRadius]
        rw [Real.exp_lt_one_iff]
        have hpos : 0 < 2 * Real.pi * B :=
          mul_pos (mul_pos (show (0 : ℝ) < 2 by norm_num) Real.pi_pos) hB
        convert neg_lt_zero.mpr hpos using 1 <;> ring
      have hAat : DifferentiableAt ℂ A (q (AffineMap.lineMap a b t)) :=
        (hAdiff _ hqmem).differentiableAt (isOpen_ball.mem_nhds hqmem)
      simp only [logarithmicDerivativeForm_apply]
      have hdir : (1 + (B : ℂ) * Complex.I) - (B : ℂ) * Complex.I = 1 := by ring
      rw [hdir, mul_one]
      rw [logDeriv_thetaCuspOneHolomorphicModel f delta hAat
        (hfactorNonzero t ht)]
    _ = C + 2 * Real.pi * Complex.I *
          (thetaCuspOneLeadingIndex f delta : ℂ) := by
      rw [intervalIntegral.integral_add intervalIntegrable_const hfactorIntegrable,
        intervalIntegral.integral_const,
        hperiodicIntegral']
      norm_num
    _ = 2 * Real.pi * Complex.I * (thetaCuspOneOrder f delta : ℂ) := by
      dsimp only [C]
      unfold thetaCuspOneOrder
      push_cast
      ring

/-- The period-one logarithmic derivative has the same exact order integral on the centered
horocycle used by the paper's scaling chart. -/
theorem exists_intervalIntegral_thetaCuspOneHolomorphicModel_centered_eq_order
    {kappa theta delta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    ∃ R > 0, ∀ B, 0 < B → thetaCuspOneQRadius B ≤ R →
      (∫ x : ℝ in -(1 / 2 : ℝ)..(1 / 2 : ℝ),
        logDeriv (thetaCuspOneHolomorphicModel f delta)
          ((x : ℂ) + (B : ℂ) * Complex.I)) =
        2 * Real.pi * Complex.I * (thetaCuspOneOrder f delta : ℂ) := by
  let A : ℂ → ℂ :=
    UpperHalfPlane.cuspFunction 1 (thetaCuspOnePeriodicPart f delta)
  let q : ℂ → ℂ := Function.Periodic.qParam 1
  have hA0 : AnalyticAt ℂ A 0 :=
    analyticAt_cuspFunction_thetaCuspOnePeriodicPart
      f delta hkappa htheta hphase
  have horder : analyticOrderAt A 0 = thetaCuspOneLeadingIndex f delta :=
    analyticOrderAt_thetaCuspOneCuspFunction_eq_leadingIndex
      f hf hkappa htheta hphase
  obtain ⟨Ri, hRi, hint⟩ :=
    exists_curveIntegral_thetaCuspOneHolomorphicModel_horizontal_eq_order
      f hf hkappa htheta hphase
  obtain ⟨Rz, hRz, hzero⟩ :=
    exists_puncturedClosedBall_ne_zero_of_analyticOrder hA0 horder
  refine ⟨min Ri Rz, lt_min hRi hRz, fun B hB hBR ↦ ?_⟩
  have hBRi : thetaCuspOneQRadius B ≤ Ri := hBR.trans (min_le_left _ _)
  have hBRz : thetaCuspOneQRadius B ≤ Rz := hBR.trans (min_le_right _ _)
  have hmodelNonzero : ∀ x : ℝ,
      thetaCuspOneHolomorphicModel f delta
        ((x : ℂ) + (B : ℂ) * Complex.I) ≠ 0 := by
    intro x
    apply mul_ne_zero (Complex.exp_ne_zero _)
    apply hzero
    · rw [dist_pos]
      exact Function.Periodic.qParam_ne_zero
        (h := (1 : ℝ)) ((x : ℂ) + (B : ℂ) * Complex.I)
    · rw [dist_zero_right]
      change ‖Function.Periodic.qParam 1
        ((x : ℂ) + (B : ℂ) * Complex.I)‖ ≤ Rz
      rw [Function.Periodic.norm_qParam]
      simp only [Complex.add_im, Complex.ofReal_im, zero_add,
        Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.I_re, mul_zero, div_one]
      simpa [thetaCuspOneQRadius] using hBRz
  let g : ℝ → ℂ := fun x ↦
    logDeriv (thetaCuspOneHolomorphicModel f delta)
      ((x : ℂ) + (B : ℂ) * Complex.I)
  have hper : ∀ x, g (x + 1) = g x := by
    intro x
    have h := logDeriv_thetaCuspOneHolomorphicModel_add_one
      f hkappa htheta hphase
      (z := (x : ℂ) + (B : ℂ) * Complex.I) (by simpa using hB)
    dsimp only [g]
    convert h using 1 <;> congr 1 <;> push_cast <;> ring
  have hneg : IntervalIntegrable g volume (-(1 / 2 : ℝ)) 0 :=
    intervalIntegrable_logDeriv_cuspOneModel_horizontal
      f hkappa htheta hphase hB (fun x _ ↦ hmodelNonzero x)
  have hmid : IntervalIntegrable g volume 0 (1 / 2 : ℝ) :=
    intervalIntegrable_logDeriv_cuspOneModel_horizontal
      f hkappa htheta hphase hB (fun x _ ↦ hmodelNonzero x)
  have hpos : IntervalIntegrable g volume (1 / 2 : ℝ) 1 :=
    intervalIntegrable_logDeriv_cuspOneModel_horizontal
      f hkappa htheta hphase hB (fun x _ ↦ hmodelNonzero x)
  have hcenter := intervalIntegral_period_one_centered g hper hneg hmid hpos
  have hpath := hint B hB hBRi
  have h01 : (∫ x : ℝ in 0..1, g x) =
      2 * Real.pi * Complex.I * (thetaCuspOneOrder f delta : ℂ) := by
    rw [thetaCuspOneHorizontalPath, curveIntegral_segment] at hpath
    calc
      (∫ x : ℝ in 0..1, g x) =
          ∫ x : ℝ in 0..1,
            logarithmicDerivativeForm (thetaCuspOneHolomorphicModel f delta)
              (AffineMap.lineMap ((B : ℂ) * Complex.I)
                (1 + (B : ℂ) * Complex.I) x)
              ((1 + (B : ℂ) * Complex.I) - (B : ℂ) * Complex.I) := by
            apply intervalIntegral.integral_congr
            intro x _
            simp only [g, logarithmicDerivativeForm_apply]
            rw [show AffineMap.lineMap ((B : ℂ) * Complex.I)
                (1 + (B : ℂ) * Complex.I) x =
                (x : ℂ) + (B : ℂ) * Complex.I by
              rw [AffineMap.lineMap_apply_module]
              simp only [Complex.real_smul]
              push_cast
              ring]
            rw [show (1 + (B : ℂ) * Complex.I) - (B : ℂ) * Complex.I = 1 by ring,
              mul_one]
      _ = _ := hpath
  exact hcenter.trans h01

/-- Exact logarithmic-derivative integral of the raw theta function in the centered paper cusp
chart.  The second term is the selected-log branch contribution which cancels the truncated
unit-arc endpoint term. -/
theorem exists_intervalIntegral_thetaPaperCuspPullback_centered_eq
    {kappa theta delta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    ∃ R > 0, ∀ B, 0 < B → thetaCuspOneQRadius B ≤ R →
      (∫ x : ℝ in -(1 / 2 : ℝ)..(1 / 2 : ℝ),
        logDeriv (fun w : ℂ ↦ thetaComplexRescaledFun f (1 - w⁻¹))
          ((x : ℂ) + (B : ℂ) * Complex.I)) =
        2 * Real.pi * Complex.I * (thetaCuspOneOrder f delta : ℂ) -
          2 * Complex.I * (kappa : ℂ) * Real.arctan (1 / (2 * B)) := by
  let A : ℂ → ℂ :=
    UpperHalfPlane.cuspFunction 1 (thetaCuspOnePeriodicPart f delta)
  have hA0 : AnalyticAt ℂ A 0 :=
    analyticAt_cuspFunction_thetaCuspOnePeriodicPart
      f delta hkappa htheta hphase
  have horder : analyticOrderAt A 0 = thetaCuspOneLeadingIndex f delta :=
    analyticOrderAt_thetaCuspOneCuspFunction_eq_leadingIndex
      f hf hkappa htheta hphase
  obtain ⟨Ri, hRi, hint⟩ :=
    exists_intervalIntegral_thetaCuspOneHolomorphicModel_centered_eq_order
      f hf hkappa htheta hphase
  obtain ⟨Rz, hRz, hzero⟩ :=
    exists_puncturedClosedBall_ne_zero_of_analyticOrder hA0 horder
  refine ⟨min Ri Rz, lt_min hRi hRz, fun B hB hBR ↦ ?_⟩
  have hBRi : thetaCuspOneQRadius B ≤ Ri := hBR.trans (min_le_left _ _)
  have hBRz : thetaCuspOneQRadius B ≤ Rz := hBR.trans (min_le_right _ _)
  have hmodelNonzero : ∀ x : ℝ,
      thetaCuspOneHolomorphicModel f delta
        ((x : ℂ) + (B : ℂ) * Complex.I) ≠ 0 := by
    intro x
    apply mul_ne_zero (Complex.exp_ne_zero _)
    apply hzero
    · rw [dist_pos]
      exact Function.Periodic.qParam_ne_zero
        (h := (1 : ℝ)) ((x : ℂ) + (B : ℂ) * Complex.I)
    · rw [dist_zero_right]
      change ‖Function.Periodic.qParam 1
        ((x : ℂ) + (B : ℂ) * Complex.I)‖ ≤ Rz
      rw [Function.Periodic.norm_qParam]
      simp only [Complex.add_im, Complex.ofReal_im, zero_add,
        Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.I_re, mul_zero, div_one]
      simpa [thetaCuspOneQRadius] using hBRz
  have hpoint : ∀ x : ℝ,
      logDeriv (fun w : ℂ ↦ thetaComplexRescaledFun f (1 - w⁻¹))
          ((x : ℂ) + (B : ℂ) * Complex.I) =
        (kappa : ℂ) * (((x : ℂ) + (B : ℂ) * Complex.I)⁻¹) +
          logDeriv (thetaCuspOneHolomorphicModel f delta)
            ((x : ℂ) + (B : ℂ) * Complex.I) := by
    intro x
    have hmodelShift : thetaCuspOneHolomorphicModel f delta
        (((x : ℂ) + (B : ℂ) * Complex.I) - 1) ≠ 0 := by
      convert hmodelNonzero (x - 1) using 1 <;> push_cast <;> ring
    have hraw := logDeriv_thetaRescaledFun_comp_sigmaOnePaper
      f hkappa htheta hphase (z := (x : ℂ) + (B : ℂ) * Complex.I)
      (by simpa using hB) hmodelShift
    have hper := logDeriv_thetaCuspOneHolomorphicModel_add_one
      f hkappa htheta hphase
      (z := ((x : ℂ) + (B : ℂ) * Complex.I) - 1) (by simpa using hB)
    rw [show ((x : ℂ) + (B : ℂ) * Complex.I) - 1 + 1 =
      (x : ℂ) + (B : ℂ) * Complex.I by ring] at hper
    rw [hraw, hper]
  have hinv : IntervalIntegrable
      (fun x : ℝ ↦ (kappa : ℂ) *
        (((x : ℂ) + (B : ℂ) * Complex.I)⁻¹)) volume
      (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := by
    apply Continuous.intervalIntegrable
    apply continuous_const.mul
    apply Continuous.inv₀ (by fun_prop)
    intro x hzero
    have him := congrArg Complex.im hzero
    simp [hB.ne'] at him
  have hmodelInt : IntervalIntegrable
      (fun x : ℝ ↦ logDeriv (thetaCuspOneHolomorphicModel f delta)
        ((x : ℂ) + (B : ℂ) * Complex.I)) volume
      (-(1 / 2 : ℝ)) (1 / 2 : ℝ) :=
    intervalIntegrable_logDeriv_cuspOneModel_horizontal
      f hkappa htheta hphase hB (fun x _ ↦ hmodelNonzero x)
  rw [intervalIntegral.integral_congr (fun x _ ↦ hpoint x),
    intervalIntegral.integral_add hinv hmodelInt,
    intervalIntegral.integral_const_mul,
    intervalIntegral_inv_centered_cusp_horizontal hB,
    hint B hB hBRi]
  push_cast
  ring

/-- The centered cusp horocycle and truncated paired unit arc have exactly cancelling selected-log
branch terms.  Their sum leaves the cusp order and the universal weight contribution. -/
theorem exists_thetaCuspContour_add_unitArc_eq
    {kappa theta delta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    ∃ R > 0, ∀ B, 0 < B → thetaCuspOneQRadius B ≤ R →
      -(∫ x : ℝ in -(1 / 2 : ℝ)..(1 / 2 : ℝ),
          logDeriv (fun w : ℂ ↦ thetaComplexRescaledFun f (1 - w⁻¹))
            ((x : ℂ) + (B : ℂ) * Complex.I)) +
        (∫ t : ℝ in thetaCuspCutAngle B..Real.pi / 2,
          thetaUnitArcPairedDensity f t) =
      -2 * Real.pi * Complex.I * (thetaCuspOneOrder f delta : ℂ) +
        (Real.pi : ℂ) * Complex.I * (kappa : ℂ) / 2 := by
  obtain ⟨Rraw, hRraw, hraw⟩ :=
    exists_intervalIntegral_thetaPaperCuspPullback_centered_eq
      f hf hkappa htheta hphase
  let Rcut : ℝ := Real.exp (-Real.pi)
  refine ⟨min Rraw Rcut, lt_min hRraw (Real.exp_pos _), fun B hB hBR ↦ ?_⟩
  have hBRraw : thetaCuspOneQRadius B ≤ Rraw := hBR.trans (min_le_left _ _)
  have hBRcut : thetaCuspOneQRadius B ≤ Rcut := hBR.trans (min_le_right _ _)
  have hBhalf : 1 / 2 ≤ B := by
    have hexp : Real.exp (-2 * Real.pi * B) ≤ Real.exp (-Real.pi) := by
      simpa only [thetaCuspOneQRadius, Rcut] using hBRcut
    have hlin := Real.exp_le_exp.mp hexp
    nlinarith [Real.pi_pos]
  have hangle0 := thetaCuspCutAngle_nonneg hB
  have hanglePi := thetaCuspCutAngle_le_pi_div_two hBhalf
  have hunit := integral_thetaUnitArcPairedDensity_interval
    f hf hkappa htheta hphase hangle0 hanglePi le_rfl
  rw [hraw B hB hBRraw, hunit]
  unfold thetaCuspCutAngle
  push_cast
  ring

end

end MeyerProblem.Appendix
