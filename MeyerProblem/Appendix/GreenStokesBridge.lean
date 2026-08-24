import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.LogDeriv
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import MeyerProblem.Appendix.CuspBoundary

/-!
# Local residue input for the theta Green--Stokes calculation

This module isolates the part of the punctured argument-principle calculation that can be proved
with the circle Cauchy API available in the pinned Mathlib revision.  It will provide the exact
small-circle contribution of a zero of finite analytic order.
-/

namespace MeyerProblem.Appendix

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENat Interval Real unitInterval

/-- The complex logarithmic-derivative one-form `F'/F dz`. -/
def logarithmicDerivativeForm (F : ℂ → ℂ) (z : ℂ) : ℂ →L[ℂ] ℂ :=
  ContinuousLinearMap.lsmul ℂ ℂ (logDeriv F z)

@[simp]
theorem logarithmicDerivativeForm_apply (F : ℂ → ℂ) (z v : ℂ) :
    logarithmicDerivativeForm F z v = logDeriv F z * v := by
  rfl

/-- Real derivative used by the smooth-homotopy theorem for the complex logarithmic-derivative
form. -/
def logarithmicDerivativeFormDeriv (F : ℂ → ℂ) (z : ℂ) :
    ℂ →L[ℝ] ℂ →L[ℂ] ℂ :=
  ((ContinuousLinearMap.lsmul ℂ ℂ).comp
    (fderiv ℂ (logDeriv F) z)).restrictScalars ℝ

@[simp]
theorem logarithmicDerivativeFormDeriv_apply (F : ℂ → ℂ) (z u v : ℂ) :
    logarithmicDerivativeFormDeriv F z u v =
      fderiv ℂ (logDeriv F) z u * v := by
  rfl

/-- The real derivative of a holomorphic complex one-form in one complex dimension is symmetric.
This is the closedness input consumed by Mathlib's smooth-homotopy theorem. -/
theorem logarithmicDerivativeFormDeriv_symm (F : ℂ → ℂ) (z u v : ℂ) :
    logarithmicDerivativeFormDeriv F z u v =
      logarithmicDerivativeFormDeriv F z v u := by
  simp only [logarithmicDerivativeFormDeriv_apply]
  let A : ℂ →L[ℂ] ℂ := fderiv ℂ (logDeriv F) z
  have hu : A u = u * A 1 := by
    calc
      A u = A (u • (1 : ℂ)) := by simp
      _ = u • A 1 := A.map_smul u 1
      _ = u * A 1 := rfl
  have hv : A v = v * A 1 := by
    calc
      A v = A (v • (1 : ℂ)) := by simp
      _ = v • A 1 := A.map_smul v 1
      _ = v * A 1 := rfl
  change A u * v = A v * u
  rw [hu, hv]
  ring

/-- Logarithmic-derivative curve integrals are invariant under every supplied `C²` homotopy whose
image stays in a zero-free holomorphic region.  Unlike a postulated argument principle, this is a
direct specialization of Mathlib's proved Poincare theorem for closed one-forms. -/
theorem curveIntegral_logarithmicDerivative_homotopy
    {F : ℂ → ℂ} {a b c d : ℂ}
    {gamma₁ : Path a b} {gamma₂ : Path c d}
    {t U : Set ℂ} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) (hFne : ∀ z ∈ U, F z ≠ 0)
    (htU : closure t ⊆ U)
    (phi : (gamma₁ : C(I, ℂ)).Homotopy gamma₂)
    (hphit : ∀ x ∈ Ioo (0 : I) 1, ∀ y ∈ Ioo (0 : I) 1,
      phi (x, y) ∈ t)
    (hphiC2 : ContDiffOn ℝ 2
      (fun xy : ℝ × ℝ ↦ Set.IccExtend zero_le_one
        (phi.extend xy.1) xy.2) (Icc 0 1)) :
    (∫ᶜ z in gamma₁, logarithmicDerivativeForm F z) +
        ∫ᶜ z in phi.evalAt 1, logarithmicDerivativeForm F z =
      (∫ᶜ z in gamma₂, logarithmicDerivativeForm F z) +
        ∫ᶜ z in phi.evalAt 0, logarithmicDerivativeForm F z := by
  have hlog : DifferentiableOn ℂ (logDeriv F) U :=
    (hF.deriv hU).div hF hFne
  have hformDeriv : ∀ z ∈ U,
      HasFDerivAt (logarithmicDerivativeForm F)
        (((ContinuousLinearMap.lsmul ℂ ℂ).comp
          (fderiv ℂ (logDeriv F) z))) z := by
    intro z hz
    exact (ContinuousLinearMap.lsmul ℂ ℂ :
      ℂ →L[ℂ] ℂ →L[ℂ] ℂ).hasFDerivAt.comp z
      (hlog.differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  apply phi.curveIntegral_add_curveIntegral_eq_of_hasFDerivWithinAt
    (dω := logarithmicDerivativeFormDeriv F) hphit
  · intro z hzt
    exact (hformDeriv z (htU (subset_closure hzt))).restrictScalars ℝ
      |>.hasFDerivWithinAt
  · exact (fun z hz ↦ (hformDeriv z (htU hz)).continuousAt.continuousWithinAt)
  · intro z _ u _ v _
    exact logarithmicDerivativeFormDeriv_symm F z u v
  · exact hphiC2

/-! ## Logarithmic-derivative pairing of the vertical sides -/

/-- The logarithmic derivative of the rescaled theta function is genuinely period two in the
upper half-plane.  The constant automorphy multiplier disappears after logarithmic
differentiation. -/
theorem logDeriv_thetaComplexRescaledFun_add_two
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) {z : ℂ} (hz : 0 < z.im) :
    logDeriv (thetaComplexRescaledFun f) (z + 2) =
      logDeriv (thetaComplexRescaledFun f) z := by
  let a : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * theta)
  have heq : (fun w : ℂ ↦ thetaComplexRescaledFun f (w + 2)) =ᶠ[nhds z]
      (fun w : ℂ ↦ a * thetaComplexRescaledFun f w) := by
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with w hw
    let uw : UpperHalfPlane := ⟨w, hw⟩
    have htranslate := thetaRescaledFun_translate_two f uw
    have hcoe : (((2 : ℝ) +ᵥ uw : UpperHalfPlane) : ℂ) = w + 2 := by
      rw [UpperHalfPlane.coe_vadd]
      push_cast
      ring
    calc
      thetaComplexRescaledFun f (w + 2) =
          thetaComplexRescaledFun f (((2 : ℝ) +ᵥ uw : UpperHalfPlane) : ℂ) := by rw [hcoe]
      _ = thetaRescaledFun f ((2 : ℝ) +ᵥ uw) := thetaComplexRescaledFun_coe f _
      _ = a * thetaRescaledFun f uw := by simpa only [a] using htranslate
      _ = a * thetaComplexRescaledFun f w := by
        rw [thetaComplexRescaledFun_coe f uw]
  have hlog := (logDeriv_congr_nhds heq).self_of_nhds
  have hdiff : DifferentiableAt ℂ (thetaComplexRescaledFun f) (z + 2) :=
    (analyticOnNhd_thetaComplexRescaledFun f (z + 2)
      (show 0 < (z + 2).im by simpa using hz)).differentiableAt
  have hshift :
      logDeriv (fun w : ℂ ↦ thetaComplexRescaledFun f (w + 2)) z =
        logDeriv (thetaComplexRescaledFun f) (z + 2) := by
    rw [show (fun w : ℂ ↦ thetaComplexRescaledFun f (w + 2)) =
      thetaComplexRescaledFun f ∘ (fun w : ℂ ↦ w + 2) by rfl]
    rw [logDeriv_comp (x := z) hdiff (by fun_prop)]
    simp
  rw [hshift] at hlog
  rw [logDeriv_const_mul z a (by exact Complex.exp_ne_zero _)] at hlog
  simpa [a] using hlog

/-- Translation by two preserves the logarithmic-derivative integral along any straight segment
whose endpoints lie in the upper half-plane. -/
theorem curveIntegral_logarithmicDerivativeForm_theta_segment_add_two
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) {z₀ z₁ : ℂ}
    (hz₀ : 0 < z₀.im) (hz₁ : 0 < z₁.im) :
    (∫ᶜ z in Path.segment (z₀ + 2) (z₁ + 2),
        logarithmicDerivativeForm (thetaComplexRescaledFun f) z) =
      ∫ᶜ z in Path.segment z₀ z₁,
        logarithmicDerivativeForm (thetaComplexRescaledFun f) z := by
  rw [curveIntegral_segment, curveIntegral_segment]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have hpoint : AffineMap.lineMap (z₀ + 2) (z₁ + 2) t =
      AffineMap.lineMap z₀ z₁ t + 2 := by
    simp only [AffineMap.lineMap_apply_module]
    module
  have hdir : (z₁ + 2) - (z₀ + 2) = z₁ - z₀ := by ring
  have him : 0 < (AffineMap.lineMap z₀ z₁ t).im := by
    rw [AffineMap.lineMap_apply_module]
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    by_cases ht1 : t = 1
    · simp [ht1, hz₁]
    · have htlt : t < 1 := lt_of_le_of_ne ht.2 ht1
      exact add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr htlt) hz₀)
        (mul_nonneg ht.1 hz₁.le)
  change logarithmicDerivativeForm (thetaComplexRescaledFun f)
      (AffineMap.lineMap (z₀ + 2) (z₁ + 2) t) ((z₁ + 2) - (z₀ + 2)) =
    logarithmicDerivativeForm (thetaComplexRescaledFun f)
      (AffineMap.lineMap z₀ z₁ t) (z₁ - z₀)
  rw [hpoint, hdir]
  simp only [logarithmicDerivativeForm_apply]
  rw [logDeriv_thetaComplexRescaledFun_add_two f him]

/-- With the boundary orientation reversed on the translated side, the two vertical
logarithmic-derivative contributions cancel exactly. -/
theorem curveIntegral_logarithmicDerivativeForm_theta_paired_segments_cancel
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) {z₀ z₁ : ℂ}
    (hz₀ : 0 < z₀.im) (hz₁ : 0 < z₁.im) :
    (∫ᶜ z in (Path.segment (z₀ + 2) (z₁ + 2)).symm,
        logarithmicDerivativeForm (thetaComplexRescaledFun f) z) +
      ∫ᶜ z in Path.segment z₀ z₁,
        logarithmicDerivativeForm (thetaComplexRescaledFun f) z = 0 := by
  rw [curveIntegral_symm,
    curveIntegral_logarithmicDerivativeForm_theta_segment_add_two f hz₀ hz₁]
  ring

/-! ## Compatibility between circle and curve integrals -/

/-- The standard positively oriented circle, parametrized on the unit interval. -/
def positiveCirclePath (c : ℂ) (r : ℝ) : Path (c + r) (c + r) :=
  Path.mk
    ⟨fun t : I ↦ circleMap c r (2 * Real.pi * (t : ℝ)), by fun_prop⟩
    (by simp [circleMap])
    (by simp [circleMap, Complex.exp_two_pi_mul_I])

@[simp]
theorem positiveCirclePath_apply (c : ℂ) (r : ℝ) (t : I) :
    positiveCirclePath c r t = circleMap c r (2 * Real.pi * (t : ℝ)) :=
  rfl

/-- Curve integration of the scalar form `G(z) dz` along `positiveCirclePath` is definitionally
compatible with Mathlib's older circle-integral API. -/
theorem curveIntegral_positiveCirclePath_eq_circleIntegral
    (G : ℂ → ℂ) (c : ℂ) (r : ℝ) :
    (∫ᶜ z in positiveCirclePath c r,
      ContinuousLinearMap.lsmul ℂ ℂ (G z)) =
      ∮ z in C(c, r), G z := by
  rw [curveIntegral_eq_intervalIntegral_deriv, circleIntegral]
  let H : ℝ → ℂ := fun theta ↦
    deriv (circleMap c r) theta * G (circleMap c r theta)
  have hintegrand :
      (∫ t : ℝ in 0..1,
        (ContinuousLinearMap.lsmul ℂ ℂ
          (G ((positiveCirclePath c r).extend t)))
          (deriv (positiveCirclePath c r).extend t)) =
        ∫ t : ℝ in 0..1, (2 * Real.pi : ℝ) • H (2 * Real.pi * t) := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le zero_le_one]
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htIoo : t ∈ Ioo (0 : ℝ) 1 := ht
    have hext : (positiveCirclePath c r).extend =ᶠ[nhds t]
        (fun s : ℝ ↦ circleMap c r (2 * Real.pi * s)) := by
      filter_upwards [isOpen_Ioo.mem_nhds htIoo] with s hs
      rw [Path.extend_apply (positiveCirclePath c r) ⟨hs.1.le, hs.2.le⟩]
      rfl
    rw [hext.self_of_nhds, hext.deriv_eq]
    have hderiv : deriv (fun s : ℝ ↦ circleMap c r (2 * Real.pi * s)) t =
        (2 * Real.pi : ℝ) • deriv (circleMap c r) (2 * Real.pi * t) := by
      exact ((differentiable_circleMap c r).differentiableAt.hasDerivAt.scomp t
        (hasDerivAt_const_mul (2 * Real.pi))).deriv
    rw [hderiv]
    simp only [H, ContinuousLinearMap.lsmul_apply]
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [hintegrand]
  simpa [H] using
    (intervalIntegral.smul_integral_comp_mul_left
      (a := 0) (b := 1) H (2 * Real.pi))

/-! ## Pulling the width-two cusp circle back to a horizontal segment -/

/-- Radius of the width-two local parameter on the horizontal line of height `Y`. -/
def thetaInfinityQRadius (Y : ℝ) : ℝ :=
  Real.exp (-Real.pi * Y)

/-- The period-two horizontal segment at height `Y`, starting at the imaginary axis. -/
def thetaInfinityHorizontalPath (Y : ℝ) :
    Path ((Y : ℂ) * Complex.I) (2 + (Y : ℂ) * Complex.I) :=
  Path.segment ((Y : ℂ) * Complex.I) (2 + (Y : ℂ) * Complex.I)

/-- Along a period-two horizontal segment, the width-two local parameter is the standard
positively oriented circle of radius `exp (-πY)`. -/
theorem qParam_two_lineMap_eq_circleMap (Y t : ℝ) :
    Function.Periodic.qParam 2
        (AffineMap.lineMap ((Y : ℂ) * Complex.I)
          (2 + (Y : ℂ) * Complex.I) t) =
      circleMap 0 (thetaInfinityQRadius Y) (2 * Real.pi * t) := by
  rw [AffineMap.lineMap_apply_module]
  simp only [Function.Periodic.qParam, thetaInfinityQRadius, circleMap,
    zero_add, Complex.ofReal_ofNat]
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  simp only [Complex.real_smul]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Pullback of the logarithmic-derivative form through the width-two local parameter.  This
turns a high horizontal segment into the small cusp circle without postulating an argument
principle. -/
theorem curveIntegral_logarithmicDerivativeForm_comp_qParam_two_horizontal
    (A : ℂ → ℂ) (hA : DifferentiableOn ℂ A (ball 0 1))
    {Y : ℝ} (hY : 0 < Y) :
    (∫ᶜ z in thetaInfinityHorizontalPath Y,
      logarithmicDerivativeForm
        (A ∘ Function.Periodic.qParam 2) z) =
      ∫ᶜ q in positiveCirclePath 0 (thetaInfinityQRadius Y),
        logarithmicDerivativeForm A q := by
  rw [thetaInfinityHorizontalPath, curveIntegral_segment,
    curveIntegral_eq_intervalIntegral_deriv]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  let a : ℂ := (Y : ℂ) * Complex.I
  let b : ℂ := 2 + (Y : ℂ) * Complex.I
  let q : ℂ → ℂ := Function.Periodic.qParam 2
  let r : ℝ := thetaInfinityQRadius Y
  have hrpos : 0 < r := Real.exp_pos _
  have hrlt : r < 1 := by
    change Real.exp (-Real.pi * Y) < 1
    rw [Real.exp_lt_one_iff]
    simpa only [neg_mul] using neg_lt_zero.mpr (mul_pos Real.pi_pos hY)
  have hext : (positiveCirclePath 0 r).extend =ᶠ[nhds t]
      (q ∘ AffineMap.lineMap a b) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [Path.extend_apply (positiveCirclePath 0 r) ⟨hs.1.le, hs.2.le⟩]
    change circleMap 0 r (2 * Real.pi * s) =
      Function.Periodic.qParam 2 (AffineMap.lineMap a b s)
    exact (qParam_two_lineMap_eq_circleMap Y s).symm
  rw [hext.self_of_nhds, hext.deriv_eq]
  have hqmem : q (AffineMap.lineMap a b t) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    change ‖Function.Periodic.qParam 2
      (AffineMap.lineMap ((Y : ℂ) * Complex.I)
        (2 + (Y : ℂ) * Complex.I) t)‖ < 1
    rw [qParam_two_lineMap_eq_circleMap]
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

/-- A finite-order zero contributes its analytic order to every sufficiently small logarithmic-
derivative circle integral.  This is the exact local residue statement needed when deleting the
zero disks in the theta-domain argument principle. -/
theorem exists_circleIntegral_logDeriv_eq_analyticOrder
    {F : ℂ → ℂ} {c : ℂ} {m : ℕ}
    (hF : AnalyticAt ℂ F c) (horder : analyticOrderAt F c = m) :
    ∃ R > 0, ∀ r, 0 < r → r ≤ R →
      (∮ z in C(c, r), logDeriv F z) =
        2 * Real.pi * Complex.I * (m : ℂ) := by
  obtain ⟨g, hg, hgc, hFg⟩ :=
    (hF.analyticOrderAt_eq_natCast).mp horder
  have hgood : ∀ᶠ z in nhds c,
      AnalyticAt ℂ g z ∧ g z ≠ 0 ∧
        F z = (z - c) ^ m * g z := by
    filter_upwards [hg.eventually_analyticAt,
      hg.continuousAt.eventually_ne hgc, hFg] with z hgz hgne hfactor
    simpa only [smul_eq_mul] using ⟨hgz, hgne, hfactor⟩
  rcases (Metric.nhds_basis_ball.eventually_iff).mp hgood with
    ⟨rho, hrho, hgood⟩
  refine ⟨rho / 2, by positivity, ?_⟩
  intro r hr hrR
  have hr_lt_rho : r < rho := by linarith
  have hclosed : closedBall c r ⊆ ball c rho :=
    closedBall_subset_ball (by simpa using hr_lt_rho)
  have hopen : ball c r ⊆ ball c rho :=
    ball_subset_closedBall.trans hclosed
  have hgdiff : DifferentiableOn ℂ g (ball c rho) := by
    intro z hz
    exact (hgood hz).1.differentiableAt.differentiableWithinAt
  have hglogdiff : DifferentiableOn ℂ (logDeriv g) (ball c rho) := by
    exact (hgdiff.deriv isOpen_ball).div hgdiff
      (fun z hz ↦ (hgood hz).2.1)
  have hglogcont : ContinuousOn (logDeriv g) (closedBall c r) :=
    (hglogdiff.mono hclosed).continuousOn
  have hglogzero : (∮ z in C(c, r), logDeriv g z) = 0 := by
    apply Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
      hr.le countable_empty hglogcont
    intro z hz
    exact hglogdiff.differentiableAt (isOpen_ball.mem_nhds (hopen hz.1))
  have hcenter : ∀ z ∈ sphere c r, z ≠ c := by
    intro z hz zc
    subst z
    rw [mem_sphere, dist_self] at hz
    exact hr.ne' hz.symm
  have hdecomp : EqOn (logDeriv F)
      (fun z ↦ (m : ℂ) * (z - c)⁻¹ + logDeriv g z)
      (sphere c r) := by
    intro z hz
    have hzclosed : z ∈ closedBall c r := sphere_subset_closedBall hz
    have hzrho : z ∈ ball c rho := hclosed hzclosed
    have hzne : z - c ≠ 0 := sub_ne_zero.mpr (hcenter z hz)
    have hpowne : (z - c) ^ m ≠ 0 := pow_ne_zero _ hzne
    have hgz : AnalyticAt ℂ g z := (hgood hzrho).1
    have hgne : g z ≠ 0 := (hgood hzrho).2.1
    have hfactor_on : F =ᶠ[nhds z]
        (fun w ↦ (w - c) ^ m * g w) := by
      filter_upwards [isOpen_ball.mem_nhds hzrho] with w hw
      exact (hgood hw).2.2
    rw [(logDeriv_congr_nhds hfactor_on).self_of_nhds]
    have hmul := logDeriv_mul
      (f := fun w : ℂ ↦ (w - c) ^ m) (g := g) z
      hpowne hgne (by fun_prop) hgz.differentiableAt
    change logDeriv (fun w : ℂ ↦ (w - c) ^ m * g w) z = _ at hmul
    rw [hmul]
    rw [logDeriv_fun_pow (f := fun w : ℂ ↦ w - c) (by fun_prop) m]
    simp only [logDeriv_apply]
    rw [deriv_fun_sub (by fun_prop) (by fun_prop)]
    simp [div_eq_mul_inv]
  have hinvcont : ContinuousOn (fun z : ℂ ↦ (m : ℂ) * (z - c)⁻¹)
      (sphere c r) := by
    exact continuousOn_const.mul <|
      (continuousOn_id.sub continuousOn_const).inv₀
        (fun z hz ↦ sub_ne_zero.mpr (hcenter z hz))
  have hinvint : CircleIntegrable (fun z : ℂ ↦ (m : ℂ) * (z - c)⁻¹) c r :=
    hinvcont.circleIntegrable hr.le
  have hglogint : CircleIntegrable (logDeriv g) c r :=
    (hglogcont.mono sphere_subset_closedBall).circleIntegrable hr.le
  rw [circleIntegral.integral_congr hr.le hdecomp]
  rw [circleIntegral.integral_add hinvint hglogint]
  rw [circleIntegral.integral_const_mul,
    circleIntegral.integral_sub_center_inv c hr.ne', hglogzero]
  ring

/-- A finite analytic order supplies a uniform zero-free punctured disk.  This exposes the
nonvanishing fact used when splitting a logarithmic derivative into cusp and exponential
pieces. -/
theorem exists_puncturedClosedBall_ne_zero_of_analyticOrder
    {F : ℂ → ℂ} {c : ℂ} {m : ℕ}
    (hF : AnalyticAt ℂ F c) (horder : analyticOrderAt F c = m) :
    ∃ R > 0, ∀ z, 0 < dist z c → dist z c ≤ R → F z ≠ 0 := by
  obtain ⟨g, hg, hgc, hFg⟩ :=
    (hF.analyticOrderAt_eq_natCast).mp horder
  have hgood : ∀ᶠ z in nhds c,
      g z ≠ 0 ∧ F z = (z - c) ^ m * g z := by
    filter_upwards [hg.continuousAt.eventually_ne hgc, hFg] with z hgne hfactor
    exact ⟨hgne, by simpa only [smul_eq_mul] using hfactor⟩
  rcases (Metric.nhds_basis_ball.eventually_iff).mp hgood with
    ⟨rho, hrho, hgood⟩
  refine ⟨rho / 2, by positivity, ?_⟩
  intro z hzc hzR
  have hzrho : z ∈ ball c rho := by
    rw [mem_ball]
    linarith
  rw [(hgood hzrho).2]
  exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (dist_pos.mp hzc)))
    (hgood hzrho).1

/-- Curve-integral form of the local logarithmic-derivative residue identity.  This is the shape
accepted directly by `curveIntegral_logarithmicDerivative_homotopy`. -/
theorem exists_curveIntegral_logarithmicDerivativeForm_positiveCirclePath_eq_analyticOrder
    {F : ℂ → ℂ} {c : ℂ} {m : ℕ}
    (hF : AnalyticAt ℂ F c) (horder : analyticOrderAt F c = m) :
    ∃ R > 0, ∀ r, 0 < r → r ≤ R →
      (∫ᶜ z in positiveCirclePath c r, logarithmicDerivativeForm F z) =
        2 * Real.pi * Complex.I * (m : ℂ) := by
  obtain ⟨R, hR, hcircle⟩ :=
    exists_circleIntegral_logDeriv_eq_analyticOrder hF horder
  refine ⟨R, hR, fun r hr hrR ↦ ?_⟩
  change (∫ᶜ z in positiveCirclePath c r,
    ContinuousLinearMap.lsmul ℂ ℂ (logDeriv F z)) = _
  rw [curveIntegral_positiveCirclePath_eq_circleIntegral]
  exact hcircle r hr hrR

/-- Argument-principle contribution of an analytic cusp function pulled back to a sufficiently
high width-two horizontal segment. -/
theorem exists_curveIntegral_logarithmicDerivativeForm_comp_qParam_two_horizontal_eq_analyticOrder
    {A : ℂ → ℂ} {m : ℕ}
    (hA₀ : AnalyticAt ℂ A 0) (horder : analyticOrderAt A 0 = m)
    (hA : DifferentiableOn ℂ A (ball 0 1)) :
    ∃ R > 0, ∀ Y, 0 < Y → thetaInfinityQRadius Y ≤ R →
      (∫ᶜ z in thetaInfinityHorizontalPath Y,
        logarithmicDerivativeForm
          (A ∘ Function.Periodic.qParam 2) z) =
        2 * Real.pi * Complex.I * (m : ℂ) := by
  obtain ⟨R, hR, hcircle⟩ :=
    exists_curveIntegral_logarithmicDerivativeForm_positiveCirclePath_eq_analyticOrder
      hA₀ horder
  refine ⟨R, hR, fun Y hY hYR ↦ ?_⟩
  rw [curveIntegral_logarithmicDerivativeForm_comp_qParam_two_horizontal A hA hY]
  exact hcircle (thetaInfinityQRadius Y)
    (by exact Real.exp_pos _) hYR

/-- The analytic order of a holomorphic cusp function is its power-series order.  This public
bridge is the order input needed by the horizontal contour theorem. -/
theorem analyticOrderAt_cuspFunction_eq_qExpansion_order
    {p : UpperHalfPlane → ℂ} {h : ℝ} {m : ℕ}
    (hF : AnalyticAt ℂ (UpperHalfPlane.cuspFunction h p) 0)
    (horder : (UpperHalfPlane.qExpansion h p).order = m) :
    analyticOrderAt (UpperHalfPlane.cuspFunction h p) 0 = m := by
  rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hF]
  constructor
  · intro n hn
    have hcoeff : (UpperHalfPlane.qExpansion h p).coeff n = 0 := by
      apply PowerSeries.coeff_of_lt_order
      rw [horder]
      exact_mod_cast hn
    rw [UpperHalfPlane.qExpansion_coeff] at hcoeff
    exact (mul_eq_zero.mp hcoeff).resolve_left
      (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n))
  · intro hderiv
    have hcoeff : (UpperHalfPlane.qExpansion h p).coeff m ≠ 0 :=
      (PowerSeries.order_eq_nat.mp horder).1
    rw [UpperHalfPlane.qExpansion_coeff, hderiv, mul_zero] at hcoeff
    exact hcoeff rfl

/-- The analytic cusp function attached to the theta expansion has the genuine first-nonzero
coefficient index as its analytic order. -/
theorem analyticOrderAt_thetaInfinityCuspFunction_eq_firstNonzeroIndex
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) :
    analyticOrderAt
        (UpperHalfPlane.cuspFunction 2 (thetaInfinityPeriodicPart f)) 0 =
      firstNonzeroIndex f hf := by
  apply analyticOrderAt_cuspFunction_eq_qExpansion_order
    (analyticAt_cuspFunction_thetaInfinityPeriodicPart f)
  exact thetaInfinityAnalyticQExpansion_order_eq f hf

/-- Exact infinity-cusp integral for the periodic factor on every sufficiently high horizontal
segment. -/
theorem exists_curveIntegral_thetaInfinityCuspFunction_horizontal_eq_firstNonzeroIndex
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) :
    ∃ R > 0, ∀ Y, 0 < Y → thetaInfinityQRadius Y ≤ R →
      (∫ᶜ z in thetaInfinityHorizontalPath Y,
        logarithmicDerivativeForm
          (UpperHalfPlane.cuspFunction 2 (thetaInfinityPeriodicPart f) ∘
            Function.Periodic.qParam 2) z) =
        2 * Real.pi * Complex.I * (firstNonzeroIndex f hf : ℂ) := by
  apply
    exists_curveIntegral_logarithmicDerivativeForm_comp_qParam_two_horizontal_eq_analyticOrder
      (analyticAt_cuspFunction_thetaInfinityPeriodicPart f)
      (analyticOrderAt_thetaInfinityCuspFunction_eq_firstNonzeroIndex f hf)
  exact UpperHalfPlane.differentiableOn_cuspFunction_ball (by norm_num)
    (thetaInfinityPeriodicPart_periodic f)
    (mdifferentiable_thetaInfinityPeriodicPart f)
    (isBoundedAtImInfty_thetaInfinityPeriodicPart f)

/-- On the upper half-plane the theta-rescaled complex function is the fractional exponential
times its analytic width-two cusp function. -/
theorem thetaComplexRescaledFun_eq_exp_mul_infinityCuspFunction
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) {z : ℂ} (hz : 0 < z.im) :
    thetaComplexRescaledFun f z =
      Complex.exp ((Real.pi : ℂ) * Complex.I * theta * z) *
        UpperHalfPlane.cuspFunction 2 (thetaInfinityPeriodicPart f)
          (Function.Periodic.qParam 2 z) := by
  let uz : UpperHalfPlane := ⟨z, hz⟩
  have hlead := thetaRescaledFun_eq_infinityLeading_mul f uz
  have hcusp : UpperHalfPlane.cuspFunction (2 : ℝ) (thetaInfinityPeriodicPart f)
      (Function.Periodic.qParam (2 : ℝ) z) = thetaInfinityPeriodicPart f uz := by
    simpa only [uz] using UpperHalfPlane.eq_cuspFunction (h := (2 : ℝ)) uz
      (by norm_num) (thetaInfinityPeriodicPart_periodic f)
  calc
    thetaComplexRescaledFun f z = thetaRescaledFun f uz :=
      thetaComplexRescaledFun_coe f uz
    _ = Complex.exp ((Real.pi : ℂ) * Complex.I * theta * z) *
        thetaInfinityPeriodicPart f uz := by simpa only [uz] using hlead
    _ = Complex.exp ((Real.pi : ℂ) * Complex.I * theta * z) *
        UpperHalfPlane.cuspFunction 2 (thetaInfinityPeriodicPart f)
          (Function.Periodic.qParam 2 z) := by
      congr 1
      simpa only [uz] using hcusp.symm

/-- Away from a cusp-function zero, logarithmic differentiation separates the genuine
fractional exponent from the analytic width-two cusp factor. -/
theorem logDeriv_thetaComplexRescaledFun_eq_infinityCuspFunction
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) {z : ℂ} (hz : 0 < z.im)
    (hcuspne : UpperHalfPlane.cuspFunction 2 (thetaInfinityPeriodicPart f)
      (Function.Periodic.qParam 2 z) ≠ 0) :
    logDeriv (thetaComplexRescaledFun f) z =
      (Real.pi : ℂ) * Complex.I * theta +
        logDeriv
          (UpperHalfPlane.cuspFunction 2 (thetaInfinityPeriodicPart f) ∘
            Function.Periodic.qParam 2) z := by
  let A : ℂ → ℂ :=
    UpperHalfPlane.cuspFunction 2 (thetaInfinityPeriodicPart f)
  let q : ℂ → ℂ := Function.Periodic.qParam 2
  let E : ℂ → ℂ :=
    fun w ↦ Complex.exp ((Real.pi : ℂ) * Complex.I * theta * w)
  have heq : thetaComplexRescaledFun f =ᶠ[nhds z]
      (fun w ↦ E w * (A ∘ q) w) := by
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with w hw
    exact thetaComplexRescaledFun_eq_exp_mul_infinityCuspFunction f hw
  have hqmem : q z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    exact Function.Periodic.norm_qParam_lt_one (h := (2 : ℝ))
      (by norm_num) hz
  have hAdiff : DifferentiableAt ℂ A (q z) :=
    (UpperHalfPlane.differentiableOn_cuspFunction_ball (h := (2 : ℝ))
      (by norm_num) (thetaInfinityPeriodicPart_periodic f)
      (mdifferentiable_thetaInfinityPeriodicPart f)
      (isBoundedAtImInfty_thetaInfinityPeriodicPart f) _ hqmem).differentiableAt
        (isOpen_ball.mem_nhds hqmem)
  have hqdiff : DifferentiableAt ℂ q z :=
    Function.Periodic.differentiable_qParam.differentiableAt
  have hcompdiff : DifferentiableAt ℂ (A ∘ q) z := hAdiff.comp z hqdiff
  have hlog := (logDeriv_congr_nhds heq).self_of_nhds
  have hEne : E z ≠ 0 := Complex.exp_ne_zero _
  have hAcne : (A ∘ q) z ≠ 0 := hcuspne
  have hmul := logDeriv_mul (f := E) (g := A ∘ q) z hEne hAcne
    (by dsimp only [E]; fun_prop) hcompdiff
  change logDeriv (fun w ↦ E w * (A ∘ q) w) z = _ at hmul
  rw [hmul] at hlog
  have hE : logDeriv E z = (Real.pi : ℂ) * Complex.I * theta := by
    change logDeriv
      (Complex.exp ∘ (fun w : ℂ ↦ (Real.pi : ℂ) * Complex.I * theta * w)) z = _
    rw [logDeriv_comp Complex.differentiableAt_exp (by fun_prop),
      Complex.logDeriv_exp]
    simp
  rw [hE] at hlog
  exact hlog

/-- Specialized to the rescaled theta series, the puncture coefficient is the genuine natural
interior order already used by `thetaEllipticOrbifoldOrder` and the truncated divisor. -/
theorem exists_circleIntegral_logDeriv_theta_eq_interiorOrder
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (z : UpperHalfPlane) :
    ∃ R > 0, ∀ r, 0 < r → r ≤ R →
      (∮ w in C((z : ℂ), r), logDeriv (thetaComplexRescaledFun f) w) =
        2 * Real.pi * Complex.I * (thetaInteriorOrder f hf z : ℂ) := by
  apply exists_circleIntegral_logDeriv_eq_analyticOrder
    (analyticOnNhd_thetaComplexRescaledFun f (z : ℂ) z.im_pos)
  exact (natCast_thetaInteriorOrder f hf z).symm

/-- The positively oriented curve integral around a theta zero is `2πi` times its genuine
interior order. -/
theorem exists_curveIntegral_logarithmicDerivativeForm_theta_positiveCirclePath_eq_interiorOrder
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (z : UpperHalfPlane) :
    ∃ R > 0, ∀ r, 0 < r → r ≤ R →
      (∫ᶜ w in positiveCirclePath (z : ℂ) r,
        logarithmicDerivativeForm (thetaComplexRescaledFun f) w) =
          2 * Real.pi * Complex.I * (thetaInteriorOrder f hf z : ℂ) := by
  apply exists_curveIntegral_logarithmicDerivativeForm_positiveCirclePath_eq_analyticOrder
    (analyticOnNhd_thetaComplexRescaledFun f (z : ℂ) z.im_pos)
  exact (natCast_thetaInteriorOrder f hf z).symm

/-- Division by `2πi` turns the small-circle integral into the actual interior multiplicity. -/
theorem exists_normalizedCircleIntegral_logDeriv_theta_eq_interiorOrder
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (z : UpperHalfPlane) :
    ∃ R > 0, ∀ r, 0 < r → r ≤ R →
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
          (∮ w in C((z : ℂ), r), logDeriv (thetaComplexRescaledFun f) w) =
        (thetaInteriorOrder f hf z : ℂ) := by
  obtain ⟨R, hR, hcircle⟩ :=
    exists_circleIntegral_logDeriv_theta_eq_interiorOrder f hf z
  refine ⟨R, hR, fun r hr hrR ↦ ?_⟩
  rw [hcircle r hr hrR]
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  field_simp

/-! ## Finite puncture families -/

/-- The natural multiplicity carried by a finite family of theta-domain punctures. -/
def thetaFinitePunctureMass
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (P : Finset UpperHalfPlane) : ℕ :=
  ∑ z ∈ P, thetaInteriorOrder f hf z

/-- One can choose a valid small-circle radius at every point, and the normalized integrals over
any smaller radii add up exactly to the finite puncture mass.  This assembles all local residue
terms without introducing zero-order data as a certificate.  The final appendix uses Tau Ceti's
generalized argument principle to perform the global contour comparison; a direct Green--Stokes
derivation from these circle integrals remains a separate optional route. -/
theorem exists_radii_normalizedCircleIntegral_logDeriv_theta_sum_eq
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (P : Finset UpperHalfPlane) :
    ∃ R : UpperHalfPlane → ℝ,
      (∀ z ∈ P, 0 < R z) ∧
      ∀ r : UpperHalfPlane → ℝ,
        (∀ z ∈ P, 0 < r z ∧ r z ≤ R z) →
        ∑ z ∈ P, (2 * Real.pi * Complex.I : ℂ)⁻¹ *
            (∮ w in C((z : ℂ), r z), logDeriv (thetaComplexRescaledFun f) w) =
          (thetaFinitePunctureMass f hf P : ℂ) := by
  classical
  choose R hR hcircle using
    fun z : UpperHalfPlane ↦
      exists_normalizedCircleIntegral_logDeriv_theta_eq_interiorOrder f hf z
  refine ⟨R, fun z _ ↦ hR z, ?_⟩
  intro r hr
  rw [thetaFinitePunctureMass, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro z hz
  exact hcircle z (r z) (hr z hz).1 (hr z hz).2

end

end MeyerProblem.Appendix
