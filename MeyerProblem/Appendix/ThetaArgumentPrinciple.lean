import MeyerProblem.Appendix.AnalyticFactorization
import MeyerProblem.Appendix.CuspContour

/-!
# The theta-polygon argument principle

This file develops the remaining topological input for the independent theta-group valence
calculation from the curve-integral and rectangle primitives.  The first layer identifies the
index of the upper half-disc boundary without appealing to a packaged winding-number theorem.
-/

namespace MeyerProblem.Appendix

noncomputable section

open Complex MeasureTheory Metric Set
open scoped Interval Real unitInterval

/-- The positively oriented upper unit semicircle, from `1` to `-1`. -/
def positiveUpperSemicirclePath : Path (1 : ℂ) (-1 : ℂ) :=
  Path.mk
    ⟨fun t : I ↦ Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I), by
      fun_prop⟩
    (by simp)
    (by simp [Complex.exp_pi_mul_I])

/-- The positively oriented lower unit semicircle, from `-1` to `1`. -/
def positiveLowerSemicirclePath : Path (-1 : ℂ) (1 : ℂ) :=
  Path.mk
    ⟨fun t : I ↦
      Complex.exp ((((Real.pi * (1 + (t : ℝ)) : ℝ)) : ℂ) * Complex.I), by
        fun_prop⟩
    (by simp [Complex.exp_pi_mul_I])
    (by simp [show Real.pi * (1 + (1 : ℝ)) = 2 * Real.pi by ring,
      Complex.exp_two_pi_mul_I])

@[simp]
theorem positiveUpperSemicirclePath_apply (t : I) :
    positiveUpperSemicirclePath t =
      Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) :=
  rfl

@[simp]
theorem positiveLowerSemicirclePath_apply (t : I) :
    positiveLowerSemicirclePath t =
      Complex.exp ((((Real.pi * (1 + (t : ℝ)) : ℝ)) : ℂ) * Complex.I) :=
  rfl

/-- The full positive unit circle is the upper semicircle followed by the lower one, at the
level of scalar curve integrals. -/
theorem curveIntegral_upper_add_lower_eq_circle (G : ℂ → ℂ)
    (hupper : CurveIntegrable
      (fun z ↦ ContinuousLinearMap.lsmul ℂ ℂ (G z)) positiveUpperSemicirclePath)
    (hlower : CurveIntegrable
      (fun z ↦ ContinuousLinearMap.lsmul ℂ ℂ (G z)) positiveLowerSemicirclePath) :
    (∫ᶜ z in positiveUpperSemicirclePath,
        ContinuousLinearMap.lsmul ℂ ℂ (G z)) +
      ∫ᶜ z in positiveLowerSemicirclePath,
        ContinuousLinearMap.lsmul ℂ ℂ (G z) =
      ∮ z in C(0, 1), G z := by
  rw [← curveIntegral_trans hupper hlower]
  rw [show positiveUpperSemicirclePath.trans positiveLowerSemicirclePath =
      (positiveCirclePath 0 1).cast (by norm_num) (by norm_num) by
    ext t
    change (positiveUpperSemicirclePath.trans positiveLowerSemicirclePath) t =
      positiveCirclePath 0 1 t
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [Path.trans_apply, dite_eq_left ht]
      simp only [positiveUpperSemicirclePath_apply, positiveCirclePath_apply, circleMap,
        zero_add]
      push_cast
      ring_nf
    · rw [Path.trans_apply, dite_eq_right ht]
      simp only [positiveLowerSemicirclePath_apply, positiveCirclePath_apply, circleMap,
        zero_add]
      push_cast
      ring_nf]
  rw [curveIntegral_cast]
  exact curveIntegral_positiveCirclePath_eq_circleIntegral G 0 1

/-- The lower semicircle can be flattened to its diameter without crossing a point in the open
upper half-plane. -/
theorem curveIntegral_lowerSemicircle_eq_segment
    (c : ℂ) (hc : 0 < c.im) :
    (∫ᶜ z in positiveLowerSemicirclePath,
        logarithmicDerivativeForm (fun w : ℂ ↦ w - c) z) =
      ∫ᶜ z in Path.segment (-1 : ℂ) 1,
        logarithmicDerivativeForm (fun w : ℂ ↦ w - c) z := by
  let gamma₁ : Path (-1 : ℂ) 1 := positiveLowerSemicirclePath
  let gamma₂ : Path (-1 : ℂ) 1 := Path.segment (-1 : ℂ) 1
  let phi : (gamma₁ : C(I, ℂ)).Homotopy gamma₂ :=
    ContinuousMap.Homotopy.affine (gamma₁ : C(I, ℂ)) (gamma₂ : C(I, ℂ))
  let t : Set ℂ := Set.range phi
  let U : Set ℂ := {z | z.im < c.im}
  have hU : IsOpen U := isOpen_lt Complex.continuous_im continuous_const
  have hF : DifferentiableOn ℂ (fun w : ℂ ↦ w - c) U := by fun_prop
  have hphiIm : ∀ s : I, ∀ u : I, (phi (s, u)).im ≤ 0 := by
    intro s u
    change (AffineMap.lineMap (gamma₁ u) (gamma₂ u) (s : ℝ)).im ≤ 0
    rw [AffineMap.lineMap_apply_module]
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    have hsin : Real.sin (Real.pi * (1 + (u : ℝ))) ≤ 0 := by
      have hu0 : 0 ≤ (u : ℝ) := u.property.1
      have hu1 : (u : ℝ) ≤ 1 := u.property.2
      rw [show Real.pi * (1 + (u : ℝ)) = Real.pi + Real.pi * (u : ℝ) by ring,
        add_comm Real.pi, Real.sin_add_pi]
      exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le hu0)
        (by nlinarith [Real.pi_pos]))
    have hgamma₁ : (gamma₁ u).im ≤ 0 := by
      change (Complex.exp
        (((Real.pi * (1 + (u : ℝ)) : ℝ) : ℂ) * Complex.I)).im ≤ 0
      rw [Complex.exp_ofReal_mul_I_im]
      exact hsin
    have hgamma₂ : (gamma₂ u).im = 0 := by
      simp [gamma₂, AffineMap.lineMap_apply_module]
    nlinarith [s.property.1, s.property.2]
  have htU : closure t ⊆ U := by
    have htcompact : IsCompact t := isCompact_range (map_continuous phi)
    rw [htcompact.isClosed.closure_eq]
    rintro z ⟨su, rfl⟩
    exact lt_of_le_of_lt (hphiIm su.1 su.2) hc
  have hFne : ∀ z ∈ U, (fun w : ℂ ↦ w - c) z ≠ 0 := by
    intro z hz hzero
    have hzc : z = c := sub_eq_zero.mp hzero
    simp [U, hzc] at hz
  have hphiC2 : ContDiffOn ℝ 2
      (fun xy : ℝ × ℝ ↦ Set.IccExtend zero_le_one
        (phi.extend xy.1) xy.2) (Icc 0 1) := by
    have heq : EqOn
        (fun xy : ℝ × ℝ ↦ Set.IccExtend zero_le_one
          (phi.extend xy.1) xy.2)
        (fun xy : ℝ × ℝ ↦
          AffineMap.lineMap
            (Complex.exp ((((Real.pi * (1 + xy.2) : ℝ)) : ℂ) * Complex.I))
            (AffineMap.lineMap (-1 : ℂ) 1 xy.2) xy.1)
        (Icc 0 1) := by
      rw [Icc_prod_eq]
      rintro ⟨s, u⟩ ⟨hs, hu⟩
      lift s to I using hs
      lift u to I using hu
      change Set.IccExtend zero_le_one (phi.extend (s : ℝ)) (u : ℝ) = _
      rw [Set.IccExtend_val, phi.extend_apply_of_mem_I s.property]
      change AffineMap.lineMap
          (Complex.exp (((Real.pi * (1 + (u : ℝ)) : ℝ) : ℂ) * Complex.I))
          (AffineMap.lineMap (-1 : ℂ) 1 (u : ℝ)) (s : ℝ) = _
      rfl
    have hExp : ContDiff ℝ 2 (fun y : ℝ ↦
        Complex.exp (((Real.pi * (1 + y) : ℝ) : ℂ) * Complex.I)) := by
      have hr : ContDiff ℝ 2 (fun y : ℝ ↦ Real.pi * (1 + y)) := by fun_prop
      exact (Complex.ofRealCLM.contDiff.comp hr).mul contDiff_const |>.cexp
    have hExp' : ContDiff ℝ 2 (fun xy : ℝ × ℝ ↦
        Complex.exp (((Real.pi * (1 + xy.2) : ℝ) : ℂ) * Complex.I)) :=
      hExp.comp contDiff_snd
    have hSeg : ContDiff ℝ 2 (fun y : ℝ ↦ AffineMap.lineMap (-1 : ℂ) 1 y) :=
      AffineMap.contDiff_lineMap _ _
    have hSeg' : ContDiff ℝ 2 (fun xy : ℝ × ℝ ↦
        AffineMap.lineMap (-1 : ℂ) 1 xy.2) := hSeg.comp contDiff_snd
    exact (hExp'.lineMap hSeg' contDiff_fst).contDiffOn.congr heq
  have h := curveIntegral_logarithmicDerivative_homotopy hU hF hFne htU phi
    (fun s hs u hu ↦ by exact ⟨⟨s, u⟩, rfl⟩) hphiC2
  have hside0 : (∫ᶜ z in phi.evalAt 0,
      logarithmicDerivativeForm (fun w : ℂ ↦ w - c) z) = 0 := by
    change (∫ᶜ z in Path.segment (gamma₁ 0) (gamma₂ 0),
      logarithmicDerivativeForm (fun w : ℂ ↦ w - c) z) = 0
    rw [gamma₁.source, gamma₂.source]
    simp
  have hside1 : (∫ᶜ z in phi.evalAt 1,
      logarithmicDerivativeForm (fun w : ℂ ↦ w - c) z) = 0 := by
    change (∫ᶜ z in Path.segment (gamma₁ 1) (gamma₂ 1),
      logarithmicDerivativeForm (fun w : ℂ ↦ w - c) z) = 0
    rw [gamma₁.target, gamma₂.target]
    simp
  rw [hside0, hside1, add_zero] at h
  simpa [gamma₁, gamma₂] using h

/-- Both semicircle integrals of the inverse kernel are genuine curve integrals whenever the pole
does not lie on the unit circle. -/
theorem curveIntegrable_semicircles_inv_sub
    (c : ℂ) (hc : ‖c‖ ≠ 1) :
    CurveIntegrable
        (fun z ↦ ContinuousLinearMap.lsmul ℂ ℂ ((z - c)⁻¹))
        positiveUpperSemicirclePath ∧
      CurveIntegrable
        (fun z ↦ ContinuousLinearMap.lsmul ℂ ℂ ((z - c)⁻¹))
        positiveLowerSemicirclePath := by
  let omega : ℂ → ℂ →L[ℂ] ℂ :=
    fun z ↦ ContinuousLinearMap.lsmul ℂ ℂ ((z - c)⁻¹)
  have homega : ContinuousOn omega (sphere (0 : ℂ) 1) := by
    have hinv : ContinuousOn (fun z : ℂ ↦ (z - c)⁻¹) (sphere (0 : ℂ) 1) :=
      (continuousOn_id.sub continuousOn_const).inv₀ (by
          intro z hz hzero
          have hzc : z = c := sub_eq_zero.mp hzero
          have hzNorm : ‖z‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hz
          exact hc (hzc ▸ hzNorm))
    exact (ContinuousLinearMap.lsmul ℂ ℂ).continuous.comp_continuousOn hinv
  have hupperSmooth : ContDiffOn ℝ 1 positiveUpperSemicirclePath.extend (Icc 0 1) := by
    have hbase : ContDiff ℝ 1 (fun t : ℝ ↦
        Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I)) := by
      have hr : ContDiff ℝ 1 (fun t : ℝ ↦ Real.pi * t) := by fun_prop
      exact (Complex.ofRealCLM.contDiff.comp hr).mul contDiff_const |>.cexp
    exact hbase.contDiffOn.congr (by
      intro t ht
      rw [Path.extend_apply positiveUpperSemicirclePath ⟨ht.1, ht.2⟩]
      rfl)
  have hlowerSmooth : ContDiffOn ℝ 1 positiveLowerSemicirclePath.extend (Icc 0 1) := by
    have hbase : ContDiff ℝ 1 (fun t : ℝ ↦
        Complex.exp (((Real.pi * (1 + t) : ℝ) : ℂ) * Complex.I)) := by
      have hr : ContDiff ℝ 1 (fun t : ℝ ↦ Real.pi * (1 + t)) := by fun_prop
      exact (Complex.ofRealCLM.contDiff.comp hr).mul contDiff_const |>.cexp
    exact hbase.contDiffOn.congr (by
      intro t ht
      rw [Path.extend_apply positiveLowerSemicirclePath ⟨ht.1, ht.2⟩]
      rfl)
  have hupperMem : ∀ t, positiveUpperSemicirclePath t ∈ sphere (0 : ℂ) 1 := by
    intro t
    rw [mem_sphere, dist_comm, dist_zero_left]
    exact Complex.norm_exp_ofReal_mul_I _
  have hlowerMem : ∀ t, positiveLowerSemicirclePath t ∈ sphere (0 : ℂ) 1 := by
    intro t
    rw [mem_sphere, dist_comm, dist_zero_left]
    exact Complex.norm_exp_ofReal_mul_I _
  exact ⟨homega.curveIntegrable_of_contDiffOn hupperSmooth hupperMem,
    homega.curveIntegrable_of_contDiffOn hlowerSmooth hlowerMem⟩

/-- The upper-half-disc boundary has index one around a point in the open upper unit half-disc. -/
theorem upperHalfDiscBoundaryIntegral_inv_sub_of_mem
    (c : ℂ) (hcIm : 0 < c.im) (hcNorm : ‖c‖ < 1) :
    (∫ᶜ z in Path.segment (-1 : ℂ) 1,
        logarithmicDerivativeForm (fun w : ℂ ↦ w - c) z) +
      ∫ᶜ z in positiveUpperSemicirclePath,
        logarithmicDerivativeForm (fun w : ℂ ↦ w - c) z =
      2 * Real.pi * Complex.I := by
  have hcircle :
      (∮ z in C(0, 1), (z - c)⁻¹) = 2 * Real.pi * Complex.I :=
    circleIntegral.integral_sub_inv_of_mem_ball (by simpa [mem_ball_zero_iff] using hcNorm)
  obtain ⟨hupperInt, hlowerInt⟩ :=
    curveIntegrable_semicircles_inv_sub c (ne_of_lt hcNorm)
  have hlower := curveIntegral_lowerSemicircle_eq_segment c hcIm
  have hfull := curveIntegral_upper_add_lower_eq_circle
    (fun z : ℂ ↦ (z - c)⁻¹) hupperInt hlowerInt
  simp only [logarithmicDerivativeForm, logDeriv_apply] at hlower
  simp only [logarithmicDerivativeForm, logDeriv_apply] at ⊢
  have hderiv : ∀ z : ℂ, deriv (fun w : ℂ ↦ w - c) z = 1 := by
    intro z
    convert (hasDerivAt_id z).sub_const c |>.deriv using 1
    simp
  simp only [hderiv, one_div] at hlower ⊢
  rw [hcircle] at hfull
  linear_combination hfull - hlower

/-- The upper-half-disc boundary has index zero around a point above and strictly outside the
unit circle. -/
theorem upperHalfDiscBoundaryIntegral_inv_sub_of_not_mem
    (c : ℂ) (hcIm : 0 < c.im) (hcNorm : 1 < ‖c‖) :
    (∫ᶜ z in Path.segment (-1 : ℂ) 1,
        logarithmicDerivativeForm (fun w : ℂ ↦ w - c) z) +
      ∫ᶜ z in positiveUpperSemicirclePath,
        logarithmicDerivativeForm (fun w : ℂ ↦ w - c) z = 0 := by
  have hne : ∀ z ∈ closedBall (0 : ℂ) 1, z - c ≠ 0 := by
    intro z hz hzero
    have hzc : z = c := sub_eq_zero.mp hzero
    have hzNorm : ‖z‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hz
    rw [hzc] at hzNorm
    linarith
  have hcircle : (∮ z in C(0, 1), (z - c)⁻¹) = 0 := by
    apply Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
      (by norm_num) countable_empty
    · exact (continuousOn_id.sub continuousOn_const).inv₀ hne
    · intro z hz
      exact (differentiableAt_id.sub_const c).inv (hne z
        (ball_subset_closedBall hz.1))
  obtain ⟨hupperInt, hlowerInt⟩ :=
    curveIntegrable_semicircles_inv_sub c (ne_of_gt hcNorm)
  have hlower := curveIntegral_lowerSemicircle_eq_segment c hcIm
  have hfull := curveIntegral_upper_add_lower_eq_circle
    (fun z : ℂ ↦ (z - c)⁻¹) hupperInt hlowerInt
  simp only [logarithmicDerivativeForm, logDeriv_apply] at hlower
  simp only [logarithmicDerivativeForm, logDeriv_apply] at ⊢
  have hderiv : ∀ z : ℂ, deriv (fun w : ℂ ↦ w - c) z = 1 := by
    intro z
    convert (hasDerivAt_id z).sub_const c |>.deriv using 1
    simp
  simp only [hderiv, one_div] at hlower ⊢
  rw [hcircle] at hfull
  linear_combination hfull - hlower

/-! ## The ideal theta boundary -/

/-- Integral around the positively oriented boundary of the upper unit half-disc: its real
diameter followed by the upper semicircle. -/
def upperHalfDiscBoundaryIntegral (G : ℂ → ℂ) : ℂ :=
  (∫ᶜ z in Path.segment (-1 : ℂ) 1,
      ContinuousLinearMap.lsmul ℂ ℂ (G z)) +
    ∫ᶜ z in positiveUpperSemicirclePath,
      ContinuousLinearMap.lsmul ℂ ℂ (G z)

/-- The ideal compact theta boundary is the boundary of the rectangle
`[-1,1] × [0,Y]` minus the boundary of its upper unit half-disc. -/
def idealThetaBoundaryIntegral (G : ℂ → ℂ) (Y : ℝ) : ℂ :=
  rectangleBoundaryIntegral G (-1) 1 0 Y - upperHalfDiscBoundaryIntegral G

theorem upperHalfDiscBoundaryIntegral_inv_sub_eq_two_pi_I
    (c : ℂ) (hcIm : 0 < c.im) (hcNorm : ‖c‖ < 1) :
    upperHalfDiscBoundaryIntegral (fun z : ℂ ↦ (z - c)⁻¹) =
      2 * Real.pi * Complex.I := by
  have h := upperHalfDiscBoundaryIntegral_inv_sub_of_mem c hcIm hcNorm
  have hderiv : ∀ z : ℂ, deriv (fun w : ℂ ↦ w - c) z = 1 := by
    intro z
    convert (hasDerivAt_id z).sub_const c |>.deriv using 1
    simp
  simpa [upperHalfDiscBoundaryIntegral, logarithmicDerivativeForm,
    logDeriv_apply, hderiv] using h

theorem upperHalfDiscBoundaryIntegral_inv_sub_eq_zero
    (c : ℂ) (hcIm : 0 < c.im) (hcNorm : 1 < ‖c‖) :
    upperHalfDiscBoundaryIntegral (fun z : ℂ ↦ (z - c)⁻¹) = 0 := by
  have h := upperHalfDiscBoundaryIntegral_inv_sub_of_not_mem c hcIm hcNorm
  have hderiv : ∀ z : ℂ, deriv (fun w : ℂ ↦ w - c) z = 1 := by
    intro z
    convert (hasDerivAt_id z).sub_const c |>.deriv using 1
    simp
  simpa [upperHalfDiscBoundaryIntegral, logarithmicDerivativeForm,
    logDeriv_apply, hderiv] using h

/-- A point strictly inside the theta region has index one around the ideal theta boundary. -/
theorem idealThetaBoundaryIntegral_inv_sub_of_mem
    (c : ℂ) {Y r : ℝ} (hr : 0 < r)
    (hx₀ : -1 ≤ c.re - r) (hx₁ : c.re + r ≤ 1)
    (hy₀ : 0 ≤ c.im - r) (hy₁ : c.im + r ≤ Y)
    (hnorm : 1 < ‖c‖) :
    idealThetaBoundaryIntegral (fun z : ℂ ↦ (z - c)⁻¹) Y =
      2 * Real.pi * Complex.I := by
  rw [idealThetaBoundaryIntegral,
    rectangleBoundaryIntegral_inv_sub_of_mem_interior c hr hx₀ hx₁ hy₀ hy₁,
    upperHalfDiscBoundaryIntegral_inv_sub_eq_zero c (by linarith) hnorm]
  ring

/-- A point in the open upper half-disc has index zero around the ideal theta boundary. -/
theorem idealThetaBoundaryIntegral_inv_sub_of_mem_upperHalfDisc
    (c : ℂ) {Y r : ℝ} (hr : 0 < r)
    (hx₀ : -1 ≤ c.re - r) (hx₁ : c.re + r ≤ 1)
    (hy₀ : 0 ≤ c.im - r) (hy₁ : c.im + r ≤ Y)
    (hnorm : ‖c‖ < 1) :
    idealThetaBoundaryIntegral (fun z : ℂ ↦ (z - c)⁻¹) Y = 0 := by
  rw [idealThetaBoundaryIntegral,
    rectangleBoundaryIntegral_inv_sub_of_mem_interior c hr hx₀ hx₁ hy₀ hy₁,
    upperHalfDiscBoundaryIntegral_inv_sub_eq_two_pi_I c (by linarith) hnorm]
  ring

end

end MeyerProblem.Appendix
