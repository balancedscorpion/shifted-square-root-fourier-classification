import MeyerProblem.Appendix.ThetaGroup
import MeyerProblem.Eta.CuspConstants
import MeyerProblem.Series.BoundaryGrowth
import Mathlib.RingTheory.PowerSeries.Order

/-!
# The second cusp of the theta group

This module develops the cusp chart at `1` for the rescaled theta-group form.  The repository's
scaling matrix is `sigmaOne = [[1, 0], [1, 1]]`; it differs from the representative
`[[1, -1], [1, 0]]` used in the paper by right multiplication by `T⁻¹`.  We keep that distinction
explicit below.

The selected logarithm of the automorphy factor is tracked exactly.  After division by the
weight factor attached to `z + 1`, translation in this chart has multiplier
`epsilon * exp (pi * I * kappa / 2 - 2 * pi * I * theta)`.  Polynomial coefficient growth then
gives only a power bound in the chart.  A one-`q` twist and mathlib's removable-singularity
theorem upgrade that bound to a holomorphic `q`-expansion.
-/

namespace MeyerProblem.Appendix

noncomputable section

open Complex Filter Function Matrix Matrix.SpecialLinearGroup Set
open scoped Manifold MatrixGroups Real Topology UpperHalfPlane

/-! ## Scaling representatives and their logarithms -/

/-- The scaling representative used in the paper, namely `[[1,-1],[1,0]]`. -/
def sigmaOnePaper : SL(2, ℤ) :=
  sigmaOne * Modular.T ^ (-1 : ℤ)

@[simp]
theorem coe_sigmaOnePaper :
    (sigmaOnePaper : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -1; 1, 0] := by
  simp [sigmaOnePaper, coe_sigmaOne]

/-- The paper representative is the repository representative with its coordinate translated
left by one. -/
theorem sigmaOnePaper_smul (z : UpperHalfPlane) :
    sigmaOnePaper • z = sigmaOne • ((-1 : ℝ) +ᵥ z) := by
  rw [sigmaOnePaper, mul_smul]
  congr 1
  simpa [Modular.T] using UpperHalfPlane.modular_T_zpow_smul z (-1 : ℤ)

/-- The upper-half-plane denominator `z + 1` for the repository's cusp-one chart. -/
def cuspOneDenominator (z : UpperHalfPlane) : UpperHalfPlane :=
  ⟨(z : ℂ) + 1, by simpa using z.im_pos⟩

@[simp]
theorem cuspOneDenominator_coe (z : UpperHalfPlane) :
    (cuspOneDenominator z : ℂ) = (z : ℂ) + 1 :=
  rfl

/-- The selected upper-half-plane logarithm of `z + 1`. -/
def cuspOneLog (z : UpperHalfPlane) : ℂ :=
  Eta.LogH (cuspOneDenominator z)

@[simp]
theorem exp_cuspOneLog (z : UpperHalfPlane) :
    Complex.exp (cuspOneLog z) = (z : ℂ) + 1 := by
  rw [cuspOneLog, Eta.exp_LogH, cuspOneDenominator_coe]

/-- The weight-compensating factor for the selected cusp-one scaling matrix. -/
def cuspOneWeightFactor (kappa : ℝ) (z : UpperHalfPlane) : ℂ :=
  Complex.exp (-(kappa : ℂ) * cuspOneLog z)

theorem cuspOneWeightFactor_ne_zero (kappa : ℝ) (z : UpperHalfPlane) :
    cuspOneWeightFactor kappa z ≠ 0 :=
  Complex.exp_ne_zero _

/-- The point to which the inversion equation is applied in the cusp-one translation
calculation. -/
def cuspOneInversionInput (z : UpperHalfPlane) : UpperHalfPlane :=
  Modular.T ^ (-2 : ℤ) • (sigmaOne • z)

@[simp]
theorem cuspOneInversionInput_coe (z : UpperHalfPlane) :
    (cuspOneInversionInput z : ℂ) =
      -((z : ℂ) + 2) / ((z : ℂ) + 1) := by
  have htranslate :
      Modular.T ^ (-2 : ℤ) • (sigmaOne • z) =
        (-2 : ℝ) +ᵥ (sigmaOne • z) := by
    simpa [Modular.T] using
      UpperHalfPlane.modular_T_zpow_smul (sigmaOne • z) (-2 : ℤ)
  rw [cuspOneInversionInput, htranslate, UpperHalfPlane.coe_vadd, sigmaOne_apply]
  push_cast
  have hden : (z : ℂ) + 1 ≠ 0 := (cuspOneDenominator z).ne_zero
  have hden' : 1 + (z : ℂ) ≠ 0 := by simpa [add_comm] using hden
  field_simp [hden, hden']
  ring

@[simp]
theorem cuspOneInversionArgument_eq (z : UpperHalfPlane) :
    thetaInversionArgument (cuspOneInversionInput z) =
      Complex.I * ((z : ℂ) + 2) / ((z : ℂ) + 1) := by
  rw [thetaInversionArgument, cuspOneInversionInput_coe]
  ring

private theorem arg_pos_of_im_pos {w : ℂ} (hw : 0 < w.im) : 0 < Complex.arg w := by
  have hnonneg : 0 ≤ Complex.arg w := Complex.arg_nonneg_iff.mpr hw.le
  exact hnonneg.lt_of_ne fun hzero ↦ by
    have himzero := (Complex.arg_eq_zero_iff.mp hzero.symm).2
    exact hw.ne' himzero

private theorem arg_lt_pi_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    Complex.arg w < Real.pi :=
  Complex.arg_lt_pi_iff.mpr (Or.inr hw.ne')

/-- Exact logarithmic bridge for the repository's cusp-one chart.  This is the branch-sensitive
identity which produces the phase `exp (pi * I * kappa / 2)`. -/
theorem LogR_cuspOneInversionArgument (z : UpperHalfPlane) :
    LogR (thetaInversionArgument (cuspOneInversionInput z)) =
      Eta.LogH (cuspOneDenominator ((1 : ℝ) +ᵥ z)) -
        Eta.LogH (cuspOneDenominator z) +
          (Real.pi : ℂ) * Complex.I / 2 := by
  let u : ℂ := (z : ℂ) + 2
  let v : ℂ := (z : ℂ) + 1
  have huim : 0 < u.im := by simpa [u] using z.im_pos
  have hvim : 0 < v.im := by simpa [v] using z.im_pos
  have hu0 : u ≠ 0 := by
    intro hzero
    rw [hzero] at huim
    simp at huim
  have hv0 : v ≠ 0 := by
    intro hzero
    rw [hzero] at hvim
    simp at hvim
  have hvarg : Complex.arg v ≠ Real.pi :=
    ne_of_lt (arg_lt_pi_of_im_pos hvim)
  have hloginv : Complex.log v⁻¹ = -Complex.log v :=
    Complex.log_inv v hvarg
  have hdivarg : Complex.arg u + Complex.arg v⁻¹ ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_inv, ite_eq_right hvarg]
    constructor
    · have huarg0 := arg_pos_of_im_pos huim
      have hvargpi := arg_lt_pi_of_im_pos hvim
      linarith
    · have huargpi := arg_lt_pi_of_im_pos huim
      have hvarg0 := arg_pos_of_im_pos hvim
      linarith
  have hlogdiv : Complex.log (u / v) = Complex.log u - Complex.log v := by
    rw [div_eq_mul_inv, Complex.log_mul hu0 (inv_ne_zero hv0) hdivarg, hloginv]
    ring
  have hdivim : (u / v).im < 0 := by
    rw [Complex.div_im]
    have hvnorm : 0 < Complex.normSq v := Complex.normSq_pos.mpr hv0
    rw [← sub_div, div_neg_iff]
    right
    refine ⟨?_, hvnorm⟩
    have hnum : u.im * v.re - u.re * v.im = -z.im := by
      simp only [u, v, Complex.add_re, Complex.add_im,
        UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
      norm_num
      ring_nf
    rw [hnum]
    exact neg_lt_zero.mpr z.im_pos
  have hIdivarg : Complex.arg Complex.I + Complex.arg (u / v) ∈
      Set.Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_I]
    constructor
    · have harglower := Complex.neg_pi_lt_arg (u / v)
      nlinarith [Real.pi_pos]
    · have hargneg : Complex.arg (u / v) < 0 :=
        Complex.arg_neg_iff.mpr hdivim
      nlinarith [Real.pi_pos]
  have hlogmul :
      Complex.log (Complex.I * (u / v)) =
        Complex.log Complex.I + Complex.log (u / v) :=
    Complex.log_mul Complex.I_ne_zero (div_ne_zero hu0 hv0) hIdivarg
  unfold LogR
  rw [cuspOneInversionArgument_eq]
  calc
    Complex.log (Complex.I * ((z : ℂ) + 2) / ((z : ℂ) + 1)) =
        Complex.log (Complex.I * (u / v)) := by
      congr 1
      dsimp only [u, v]
      ring
    _ = Complex.log Complex.I + Complex.log (u / v) := hlogmul
    _ = Complex.log Complex.I + (Complex.log u - Complex.log v) := by rw [hlogdiv]
    _ = Eta.LogH (cuspOneDenominator ((1 : ℝ) +ᵥ z)) -
          Eta.LogH (cuspOneDenominator z) +
            (Real.pi : ℂ) * Complex.I / 2 := by
      rw [Complex.log_I]
      simp only [Eta.LogH, cuspOneDenominator_coe, UpperHalfPlane.coe_vadd]
      norm_num only [ofReal_one]
      rw [show (1 : ℂ) + (z : ℂ) + 1 = u by dsimp only [u]; ring,
        show (z : ℂ) + 1 = v by rfl]
      ring

/-! ## The scaled form and its quasi-period -/

/-- Translation by minus two is the inverse of the defining theta translation. -/
theorem thetaRescaledFun_translate_neg_two
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) :
    thetaRescaledFun f ((-2 : ℝ) +ᵥ z) =
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * theta)) *
        thetaRescaledFun f z := by
  have h := thetaRescaledFun_translate_two f ((-2 : ℝ) +ᵥ z)
  have hvadd : (2 : ℝ) +ᵥ ((-2 : ℝ) +ᵥ z) = z := by
    rw [← add_vadd]
    norm_num
  rw [hvadd] at h
  have hp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * theta) ≠ 0 :=
    Complex.exp_ne_zero _
  apply mul_left_cancel₀ hp
  rw [← h]
  rw [← mul_assoc, ← Complex.exp_add]
  convert one_mul (thetaRescaledFun f z) using 1 <;> simp

/-- The unscaled rescaled form in the cusp-one chart. -/
def thetaCuspOneRawPullback
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) : ℂ :=
  thetaRescaledFun f (sigmaOne • z)

/-- The branch-corrected cusp-one form for the repository's scaling representative. -/
def thetaCuspOneScaledFun
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) : ℂ :=
  cuspOneWeightFactor kappa z * thetaCuspOneRawPullback f z

@[simp]
theorem thetaCuspOneScaledFun_apply
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) :
    thetaCuspOneScaledFun f z =
      cuspOneWeightFactor kappa z * thetaRescaledFun f (sigmaOne • z) :=
  rfl

/-- The equivalent scaled form using the paper's representative `[[1,-1],[1,0]]`. -/
def thetaCuspOnePaperScaledFun
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) : ℂ :=
  Complex.exp (-(kappa : ℂ) * Eta.LogH z) *
    thetaRescaledFun f (sigmaOnePaper • z)

/-- Explicit bridge between the two scaling representatives. -/
theorem thetaCuspOnePaperScaledFun_eq
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) :
    thetaCuspOnePaperScaledFun f z =
      thetaCuspOneScaledFun f ((-1 : ℝ) +ᵥ z) := by
  rw [thetaCuspOnePaperScaledFun, thetaCuspOneScaledFun_apply,
    sigmaOnePaper_smul]
  congr 2
  unfold cuspOneLog
  congr 2
  apply UpperHalfPlane.ext
  simp only [cuspOneDenominator_coe, UpperHalfPlane.coe_vadd]
  push_cast
  ring

/-- Transformation of the raw cusp-one pullback before the weight factor is cancelled. -/
theorem thetaCuspOneRawPullback_translate_one
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) :
    thetaCuspOneRawPullback f ((1 : ℝ) +ᵥ z) =
      epsilon *
        rightHalfPower (thetaInversionArgument (cuspOneInversionInput z)) kappa *
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * theta)) *
            thetaCuspOneRawPullback f z := by
  rw [thetaCuspOneRawPullback, sigmaOne_translate_one]
  simp only [mul_smul]
  rw [thetaRescaledFun_S]
  change epsilon *
      rightHalfPower (thetaInversionArgument (cuspOneInversionInput z)) kappa *
        thetaRescaledFun f (cuspOneInversionInput z) = _
  have hinput : cuspOneInversionInput z = (-2 : ℝ) +ᵥ (sigmaOne • z) := by
    unfold cuspOneInversionInput
    simpa [Modular.T] using
      UpperHalfPlane.modular_T_zpow_smul (sigmaOne • z) (-2 : ℤ)
  rw [hinput, thetaRescaledFun_translate_neg_two]
  unfold thetaCuspOneRawPullback
  ring

/-- The exact constant multiplier of the branch-corrected cusp-one form. -/
def thetaCuspOneMultiplier (kappa theta : ℝ) (epsilon : ℂ) : ℂ :=
  epsilon * Complex.exp
    ((kappa : ℂ) * ((Real.pi : ℂ) * Complex.I / 2) -
      2 * (Real.pi : ℂ) * Complex.I * theta)

/-- Quasi-periodicity in the selected width-one cusp chart. -/
theorem thetaCuspOneScaledFun_translate_one
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) :
    thetaCuspOneScaledFun f ((1 : ℝ) +ᵥ z) =
      thetaCuspOneMultiplier kappa theta epsilon * thetaCuspOneScaledFun f z := by
  change cuspOneWeightFactor kappa ((1 : ℝ) +ᵥ z) *
      thetaCuspOneRawPullback f ((1 : ℝ) +ᵥ z) =
    thetaCuspOneMultiplier kappa theta epsilon *
      (cuspOneWeightFactor kappa z * thetaCuspOneRawPullback f z)
  rw [thetaCuspOneRawPullback_translate_one]
  unfold thetaCuspOneMultiplier cuspOneWeightFactor rightHalfPower
  rw [LogR_cuspOneInversionArgument]
  unfold cuspOneLog
  let L₁ : ℂ := Eta.LogH (cuspOneDenominator ((1 : ℝ) +ᵥ z))
  let L₀ : ℂ := Eta.LogH (cuspOneDenominator z)
  let P : ℂ := (Real.pi : ℂ) * Complex.I / 2
  let E : ℂ := 2 * (Real.pi : ℂ) * Complex.I * theta
  have hexp :
      Complex.exp (-(kappa : ℂ) * L₁) *
          Complex.exp ((kappa : ℂ) * (L₁ - L₀ + P)) * Complex.exp (-E) =
        Complex.exp ((kappa : ℂ) * P - E) *
          Complex.exp (-(kappa : ℂ) * L₀) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  change Complex.exp (-(kappa : ℂ) * L₁) *
        (epsilon * Complex.exp ((kappa : ℂ) * (L₁ - L₀ + P)) *
          Complex.exp (-E) * thetaCuspOneRawPullback f z) =
      epsilon * Complex.exp ((kappa : ℂ) * P - E) *
        (Complex.exp (-(kappa : ℂ) * L₀) * thetaCuspOneRawPullback f z)
  calc
    _ = epsilon *
        ((Complex.exp (-(kappa : ℂ) * L₁) *
          Complex.exp ((kappa : ℂ) * (L₁ - L₀ + P)) * Complex.exp (-E)) *
            thetaCuspOneRawPullback f z) := by ring
    _ = epsilon *
        ((Complex.exp ((kappa : ℂ) * P - E) *
          Complex.exp (-(kappa : ℂ) * L₀)) * thetaCuspOneRawPullback f z) := by
      rw [hexp]
    _ = _ := by ring

/-! ## Canonical cusp exponent -/

/-- A real phase `delta` representing the sign/multiplier `epsilon`. -/
def thetaCuspOneRawExponent (kappa theta delta : ℝ) : ℝ :=
  kappa / 4 - theta + delta

/-- The representative in `[0,1)` of the cusp-one exponent. -/
def thetaCuspOneExponent (kappa theta delta : ℝ) : ℝ :=
  Int.fract (thetaCuspOneRawExponent kappa theta delta)

theorem thetaCuspOneExponent_nonneg (kappa theta delta : ℝ) :
    0 ≤ thetaCuspOneExponent kappa theta delta :=
  Int.fract_nonneg _

theorem thetaCuspOneExponent_lt_one (kappa theta delta : ℝ) :
    thetaCuspOneExponent kappa theta delta < 1 :=
  Int.fract_lt_one _

/-- The multiplier is the exponential of the raw cusp exponent when `delta` represents
`epsilon`. -/
theorem thetaCuspOneMultiplier_eq_exp_rawExponent
    (kappa theta delta : ℝ) (epsilon : ℂ)
    (hepsilon : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    thetaCuspOneMultiplier kappa theta epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        thetaCuspOneRawExponent kappa theta delta) := by
  rw [thetaCuspOneMultiplier, hepsilon, ← Complex.exp_add]
  congr 1
  unfold thetaCuspOneRawExponent
  push_cast
  ring

/-- Replacing the raw exponent by its fractional part leaves its exponential unchanged. -/
theorem exp_rawExponent_eq_exp_exponent (kappa theta delta : ℝ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        thetaCuspOneRawExponent kappa theta delta) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        thetaCuspOneExponent kappa theta delta) := by
  let a : ℝ := thetaCuspOneRawExponent kappa theta delta
  have ha : Int.fract a + (⌊a⌋ : ℝ) = a := Int.fract_add_floor a
  have haC : (a : ℂ) = ((Int.fract a : ℝ) : ℂ) + ((⌊a⌋ : ℤ) : ℂ) := by
    exact_mod_cast ha.symm
  calc
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        thetaCuspOneRawExponent kappa theta delta) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * a) := rfl
    _ = Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (((Int.fract a : ℝ) : ℂ) + ((⌊a⌋ : ℤ) : ℂ))) := by rw [haC]
    _ = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((Int.fract a : ℝ) : ℂ)) *
          Complex.exp ((⌊a⌋ : ℤ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    _ = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((Int.fract a : ℝ) : ℂ)) := by
      rw [Complex.exp_int_mul_two_pi_mul_I, mul_one]
    _ = Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          thetaCuspOneExponent kappa theta delta) := rfl

theorem thetaCuspOneMultiplier_eq_exp_exponent
    (kappa theta delta : ℝ) (epsilon : ℂ)
    (hepsilon : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    thetaCuspOneMultiplier kappa theta epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        thetaCuspOneExponent kappa theta delta) := by
  rw [thetaCuspOneMultiplier_eq_exp_rawExponent kappa theta delta epsilon hepsilon,
    exp_rawExponent_eq_exp_exponent]

/-! ## Holomorphy in the chart -/

theorem mdifferentiable_automorphicSeries_toFun
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) :
    MDiff (AutomorphicSeries.toFun f) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact (AutomorphicSeries.differentiableOn_toComplexFun f).congr
    (fun z hz ↦ by
      simp only [Function.comp_apply,
        UpperHalfPlane.ofComplex_apply_of_im_pos hz]
      exact (AutomorphicSeries.toComplexFun_coe f ⟨z, hz⟩).symm)

theorem mdifferentiable_thetaRescaledFun
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) :
    MDiff (thetaRescaledFun f) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hdiff : DifferentiableOn ℂ
      (fun z : ℂ ↦ AutomorphicSeries.toComplexFun f (z / 2))
      UpperHalfPlane.upperHalfPlaneSet := by
    intro z hz
    have hzhalf : z / 2 ∈ UpperHalfPlane.upperHalfPlaneSet := by
      change 0 < (z / 2).im
      simpa using div_pos hz (by norm_num : (0 : ℝ) < 2)
    have hout : DifferentiableAt ℂ (AutomorphicSeries.toComplexFun f) (z / 2) :=
      ((AutomorphicSeries.differentiableOn_toComplexFun f) (z / 2) hzhalf).differentiableAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hzhalf)
    exact (hout.comp z (by fun_prop)).differentiableWithinAt
  exact hdiff.congr (fun z hz ↦ by
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz,
      thetaRescaledFun]
    exact (AutomorphicSeries.toComplexFun_coe f (thetaHalf ⟨z, hz⟩)).symm)

theorem mdifferentiable_cuspOneWeightFactor (kappa : ℝ) :
    MDiff (cuspOneWeightFactor kappa) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  let g : ℂ → ℂ := fun z ↦
    Complex.exp (-(kappa : ℂ) * Complex.log (z + 1))
  have hg : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    fun_prop (disch :=
      have him : 0 < (z + 1).im := by simpa using hz
      exact Or.inr him.ne')
  exact hg.congr (fun z hz ↦ by
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz,
      cuspOneWeightFactor, cuspOneLog, Eta.LogH, cuspOneDenominator_coe]
    rfl)

theorem mdifferentiable_thetaCuspOneRawPullback
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) :
    MDiff (thetaCuspOneRawPullback f) := by
  exact (mdifferentiable_thetaRescaledFun f).comp
    (UpperHalfPlane.mdifferentiable_smul (by simp))

theorem mdifferentiable_thetaCuspOneScaledFun
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) :
    MDiff (thetaCuspOneScaledFun f) :=
  (mdifferentiable_cuspOneWeightFactor kappa).mul
    (mdifferentiable_thetaCuspOneRawPullback f)

/-! ## Polynomial growth in a width-one strip -/

private theorem sigmaOne_smul_im (z : UpperHalfPlane) :
    (sigmaOne • z).im =
      z.im / Complex.normSq ((z : ℂ) + 1) := by
  rw [← UpperHalfPlane.coe_im, sigmaOne_apply]
  rw [Complex.div_im, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, UpperHalfPlane.coe_re,
    UpperHalfPlane.coe_im]
  norm_num
  field_simp
  ring

private theorem thetaHalf_sigmaOne_smul_im (z : UpperHalfPlane) :
    (thetaHalf (sigmaOne • z)).im =
      z.im / (2 * Complex.normSq ((z : ℂ) + 1)) := by
  rw [thetaHalf_im, sigmaOne_smul_im]
  ring

private theorem normSq_cuspOneDenominator_pos (z : UpperHalfPlane) :
    0 < Complex.normSq ((z : ℂ) + 1) :=
  Complex.normSq_pos.mpr (cuspOneDenominator z).ne_zero

private theorem thetaHalf_sigmaOne_smul_im_le_one
    (z : UpperHalfPlane) (hy : 1 ≤ z.im) :
    (thetaHalf (sigmaOne • z)).im ≤ 1 := by
  rw [thetaHalf_sigmaOne_smul_im]
  have hden : 0 < 2 * Complex.normSq ((z : ℂ) + 1) :=
    mul_pos (by norm_num) (normSq_cuspOneDenominator_pos z)
  apply (div_le_iff₀ hden).mpr
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, UpperHalfPlane.coe_re,
    UpperHalfPlane.coe_im]
  norm_num
  nlinarith [sq_nonneg (z.re + 1), sq_nonneg z.im]

private theorem normSq_cuspOneDenominator_le
    (z : UpperHalfPlane) (hy : 1 ≤ z.im)
    (hre₀ : 0 ≤ z.re) (hre₁ : z.re ≤ 1) :
    Complex.normSq ((z : ℂ) + 1) ≤ 5 * z.im ^ 2 := by
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, UpperHalfPlane.coe_re,
    UpperHalfPlane.coe_im]
  norm_num
  nlinarith [sq_nonneg (z.re + 1), sq_nonneg z.im]

private theorem thetaHalf_sigmaOne_smul_im_inv_le
    (z : UpperHalfPlane)
    (hSq : Complex.normSq ((z : ℂ) + 1) ≤ 5 * z.im ^ 2) :
    ((thetaHalf (sigmaOne • z)).im)⁻¹ ≤ 10 * z.im := by
  rw [thetaHalf_sigmaOne_smul_im, inv_div]
  apply (div_le_iff₀ z.im_pos).mpr
  nlinarith

private theorem norm_cuspOneDenominator_ge_one
    (z : UpperHalfPlane) (hy : 1 ≤ z.im) :
    1 ≤ ‖(z : ℂ) + 1‖ := by
  calc
    1 ≤ z.im := hy
    _ = |((z : ℂ) + 1).im| := by
      simp only [Complex.add_im, UpperHalfPlane.coe_im]
      norm_num
      rw [abs_of_pos z.im_pos]
    _ ≤ ‖(z : ℂ) + 1‖ := Complex.abs_im_le_norm _

private theorem norm_cuspOneWeightFactor_le_one
    (kappa : ℝ) (hkappa : 0 ≤ kappa)
    (z : UpperHalfPlane) (hy : 1 ≤ z.im) :
    ‖cuspOneWeightFactor kappa z‖ ≤ 1 := by
  rw [cuspOneWeightFactor, Complex.norm_exp, Real.exp_le_one_iff]
  have hlog : 0 ≤ Real.log ‖(z : ℂ) + 1‖ :=
    Real.log_nonneg (norm_cuspOneDenominator_ge_one z hy)
  simp only [cuspOneLog, Eta.LogH, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.log_re,
    cuspOneDenominator_coe]
  nlinarith

/-- Polynomial coefficient growth gives a polynomial bound for the branch-corrected cusp-one
form in the standard width-one strip. -/
theorem exists_thetaCuspOneScaledFun_bound_on_strip
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N : ℕ, ∃ A : ℝ, ∀ z : UpperHalfPlane,
      A ≤ z.im → 0 ≤ z.re → z.re ≤ 1 →
        ‖thetaCuspOneScaledFun f z‖ ≤ K * z.im ^ N := by
  rcases ShiftedQSeries.exists_norm_sum_le_inv_im_pow
      (AutomorphicSeries.coeff_polynomialGrowth f) htheta with ⟨C, hC, N, hnum⟩
  let K : ℝ := C * 10 ^ N
  refine ⟨K, mul_nonneg hC (by positivity), N, 1, ?_⟩
  intro z hy hre₀ hre₁
  have hSq := normSq_cuspOneDenominator_le z hy hre₀ hre₁
  have himInv : ((thetaHalf (sigmaOne • z)).im)⁻¹ ≤ 10 * z.im :=
    thetaHalf_sigmaOne_smul_im_inv_le z hSq
  have hnumRaw := hnum ((thetaHalf (sigmaOne • z) : UpperHalfPlane) : ℂ)
    (by simpa using (thetaHalf (sigmaOne • z)).im_pos)
    (by simpa using thetaHalf_sigmaOne_smul_im_le_one z hy)
  have hraw : ‖thetaCuspOneRawPullback f z‖ ≤ C * (10 * z.im) ^ N := by
    change ‖ShiftedQSeries.sum (AutomorphicSeries.coeff f) theta
      (thetaHalf (sigmaOne • z) : ℂ)‖ ≤ C * (10 * z.im) ^ N
    exact hnumRaw.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (inv_nonneg.mpr (thetaHalf (sigmaOne • z)).im_pos.le)
        himInv N) hC)
  rw [thetaCuspOneScaledFun, norm_mul]
  calc
    ‖cuspOneWeightFactor kappa z‖ * ‖thetaCuspOneRawPullback f z‖ ≤
        1 * (C * (10 * z.im) ^ N) :=
      mul_le_mul (norm_cuspOneWeightFactor_le_one kappa hkappa z hy) hraw
        (norm_nonneg _) zero_le_one
    _ = K * z.im ^ N := by
      dsimp only [K]
      rw [mul_pow]
      ring

/-! ## Periodic part and the one-`q` twist -/

/-- Removing the canonical fractional exponent produces a genuinely period-one function. -/
def thetaCuspOnePeriodicPart
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (delta : ℝ)
    (z : UpperHalfPlane) : ℂ :=
  Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I *
      thetaCuspOneExponent kappa theta delta) * (z : ℂ)) *
    thetaCuspOneScaledFun f z

@[simp]
theorem thetaCuspOnePeriodicPart_apply
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (delta : ℝ)
    (z : UpperHalfPlane) :
    thetaCuspOnePeriodicPart f delta z =
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I *
        thetaCuspOneExponent kappa theta delta) * (z : ℂ)) *
        thetaCuspOneScaledFun f z :=
  rfl

theorem thetaCuspOnePeriodicPart_vadd_one
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (delta : ℝ)
    (hepsilon : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta))
    (z : UpperHalfPlane) :
    thetaCuspOnePeriodicPart f delta ((1 : ℝ) +ᵥ z) =
      thetaCuspOnePeriodicPart f delta z := by
  rw [thetaCuspOnePeriodicPart_apply, thetaCuspOnePeriodicPart_apply,
    thetaCuspOneScaledFun_translate_one,
    thetaCuspOneMultiplier_eq_exp_exponent kappa theta delta epsilon hepsilon,
    UpperHalfPlane.coe_vadd]
  push_cast
  let a : ℂ := 2 * (Real.pi : ℂ) * Complex.I *
    thetaCuspOneExponent kappa theta delta
  change Complex.exp (-a * ((1 : ℂ) + (z : ℂ))) *
      (Complex.exp a * thetaCuspOneScaledFun f z) =
    Complex.exp (-a * (z : ℂ)) * thetaCuspOneScaledFun f z
  rw [show -a * ((1 : ℂ) + (z : ℂ)) = -a + -a * (z : ℂ) by ring,
    Complex.exp_add]
  have ha : Complex.exp (-a) * Complex.exp a = 1 := by
    rw [← Complex.exp_add]
    simp
  calc
    Complex.exp (-a) * Complex.exp (-a * (z : ℂ)) *
          (Complex.exp a * thetaCuspOneScaledFun f z) =
        (Complex.exp (-a) * Complex.exp a) *
          (Complex.exp (-a * (z : ℂ)) * thetaCuspOneScaledFun f z) := by ring
    _ = _ := by rw [ha, one_mul]

/-- Period-one form expected by mathlib's cusp-function API. -/
theorem thetaCuspOnePeriodicPart_periodic
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (delta : ℝ)
    (hepsilon : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    Function.Periodic
      (thetaCuspOnePeriodicPart f delta ∘ UpperHalfPlane.ofComplex) 1 := by
  intro z
  by_cases hz : 0 < z.im
  · have hz' : 0 < (z + 1).im := by simpa using hz
    simp only [Function.comp_apply,
      UpperHalfPlane.ofComplex_apply_of_im_pos hz,
      UpperHalfPlane.ofComplex_apply_of_im_pos hz']
    have harg :
        (⟨z + 1, hz'⟩ : UpperHalfPlane) =
          (1 : ℝ) +ᵥ (⟨z, hz⟩ : UpperHalfPlane) := by
      apply UpperHalfPlane.ext
      simp only [UpperHalfPlane.coe_vadd]
      push_cast
      ring
    rw [harg]
    exact thetaCuspOnePeriodicPart_vadd_one f delta hepsilon ⟨z, hz⟩
  · have hzle : z.im ≤ 0 := le_of_not_gt hz
    have hzle' : (z + 1).im ≤ 0 := by simpa using hzle
    rw [Function.comp_apply, Function.comp_apply,
      UpperHalfPlane.ofComplex_apply_eq_of_im_nonpos hzle' hzle]

/-- The one-`q` twist which excludes a negative integral Fourier mode. -/
def thetaCuspOneTwist
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (delta : ℝ)
    (z : UpperHalfPlane) : ℂ :=
  Function.Periodic.qParam 1 (z : ℂ) * thetaCuspOnePeriodicPart f delta z

@[simp]
theorem thetaCuspOneTwist_apply
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (delta : ℝ)
    (z : UpperHalfPlane) :
    thetaCuspOneTwist f delta z =
      Function.Periodic.qParam 1 (z : ℂ) * thetaCuspOnePeriodicPart f delta z :=
  rfl

private theorem qParam_one_add_one (z : ℂ) :
    Function.Periodic.qParam 1 (z + 1) = Function.Periodic.qParam 1 z := by
  simp only [Function.Periodic.qParam, ofReal_one, div_one]
  rw [mul_add, Complex.exp_add]
  simp

theorem thetaCuspOneTwist_periodic
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (delta : ℝ)
    (hepsilon : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    Function.Periodic
      (thetaCuspOneTwist f delta ∘ UpperHalfPlane.ofComplex) 1 := by
  intro z
  by_cases hz : 0 < z.im
  · have hz' : 0 < (z + 1).im := by simpa using hz
    simp only [Function.comp_apply,
      UpperHalfPlane.ofComplex_apply_of_im_pos hz,
      UpperHalfPlane.ofComplex_apply_of_im_pos hz', thetaCuspOneTwist]
    rw [qParam_one_add_one]
    have harg :
        (⟨z + 1, hz'⟩ : UpperHalfPlane) =
          (1 : ℝ) +ᵥ (⟨z, hz⟩ : UpperHalfPlane) := by
      apply UpperHalfPlane.ext
      simp only [UpperHalfPlane.coe_vadd]
      push_cast
      ring
    rw [harg, thetaCuspOnePeriodicPart_vadd_one f delta hepsilon]
  · have hzle : z.im ≤ 0 := le_of_not_gt hz
    have hzle' : (z + 1).im ≤ 0 := by simpa using hzle
    rw [Function.comp_apply, Function.comp_apply,
      UpperHalfPlane.ofComplex_apply_eq_of_im_nonpos hzle' hzle]

theorem mdifferentiable_thetaCuspOnePeriodicPart
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (delta : ℝ) :
    MDiff (thetaCuspOnePeriodicPart f delta) := by
  have hexp : MDiff (fun z : UpperHalfPlane ↦
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I *
        thetaCuspOneExponent kappa theta delta) * (z : ℂ))) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I *
          thetaCuspOneExponent kappa theta delta) * z))
        UpperHalfPlane.upperHalfPlaneSet := by fun_prop
    exact hdiff.congr (fun z hz ↦ by
      simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz])
  exact hexp.mul (mdifferentiable_thetaCuspOneScaledFun f)

theorem mdifferentiable_thetaCuspOneTwist
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (delta : ℝ) :
    MDiff (thetaCuspOneTwist f delta) := by
  have hq : MDiff (fun z : UpperHalfPlane ↦
      Function.Periodic.qParam 1 (z : ℂ)) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine (Function.Periodic.differentiable_qParam (h := (1 : ℝ))).differentiableOn.congr ?_
    intro z hz
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  exact hq.mul (mdifferentiable_thetaCuspOnePeriodicPart f delta)

private def cuspOneStripRepresentative (z : UpperHalfPlane) : UpperHalfPlane :=
  ((-(⌊z.re⌋ : ℤ) : ℝ) +ᵥ z)

@[simp]
private theorem cuspOneStripRepresentative_im (z : UpperHalfPlane) :
    (cuspOneStripRepresentative z).im = z.im := by
  simp [cuspOneStripRepresentative]

private theorem cuspOneStripRepresentative_re_nonneg (z : UpperHalfPlane) :
    0 ≤ (cuspOneStripRepresentative z).re := by
  change 0 ≤ -((⌊z.re⌋ : ℤ) : ℝ) + z.re
  linarith [Int.floor_le z.re]

private theorem cuspOneStripRepresentative_re_le_one (z : UpperHalfPlane) :
    (cuspOneStripRepresentative z).re ≤ 1 := by
  change -((⌊z.re⌋ : ℤ) : ℝ) + z.re ≤ 1
  linarith [Int.lt_floor_add_one z.re]

private theorem cuspOneStripRepresentative_eq_ofComplex (z : UpperHalfPlane) :
    UpperHalfPlane.ofComplex
      ((z : ℂ) + ((-⌊z.re⌋ : ℤ) : ℂ)) = cuspOneStripRepresentative z := by
  have him : 0 < ((z : ℂ) + ((-⌊z.re⌋ : ℤ) : ℂ)).im := by
    simpa using z.im_pos
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos him]
  apply UpperHalfPlane.ext
  simp only [cuspOneStripRepresentative, UpperHalfPlane.coe_vadd]
  push_cast
  ring

private theorem thetaCuspOneTwist_stripRepresentative
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (delta : ℝ)
    (hepsilon : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta))
    (z : UpperHalfPlane) :
    thetaCuspOneTwist f delta (cuspOneStripRepresentative z) =
      thetaCuspOneTwist f delta z := by
  have hp := (thetaCuspOneTwist_periodic f delta hepsilon).int_mul
    (-⌊z.re⌋) (z : ℂ)
  simp only [Function.comp_apply, mul_one] at hp
  rw [cuspOneStripRepresentative_eq_ofComplex,
    UpperHalfPlane.ofComplex_apply_of_im_pos z.im_pos] at hp
  exact hp

/-- Polynomial growth, holomorphy, and quasi-periodicity exclude a negative Fourier mode: one
ordinary `q`-factor times the periodic part tends to zero at the cusp. -/
theorem thetaCuspOneTwist_isZeroAtImInfty
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (delta : ℝ)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    UpperHalfPlane.IsZeroAtImInfty (thetaCuspOneTwist f delta) := by
  rcases exists_thetaCuspOneScaledFun_bound_on_strip f hkappa htheta with
    ⟨K, hK, N, A, hbound⟩
  let alpha : ℝ := thetaCuspOneExponent kappa theta delta
  let b : ℝ := 2 * Real.pi * (1 - alpha)
  have hb : 0 < b := mul_pos (mul_pos (by norm_num) Real.pi_pos)
    (sub_pos.mpr (thetaCuspOneExponent_lt_one kappa theta delta))
  have him : Tendsto (fun z : UpperHalfPlane ↦ z.im)
      UpperHalfPlane.atImInfty atTop := by
    rw [UpperHalfPlane.atImInfty]
    exact tendsto_comap
  have hdecayBase :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (N : ℝ) b hb).comp him
  have hdecay := Filter.Tendsto.const_mul K hdecayBase
  simp only [Function.comp_apply, Real.rpow_natCast, mul_zero] at hdecay
  have hdecay' :
      Tendsto (fun z : UpperHalfPlane ↦
        K * z.im ^ N * Real.exp (-b * z.im))
        UpperHalfPlane.atImInfty (nhds 0) := by
    convert hdecay using 1
    funext z
    ring
  have htwistBound : ∀ᶠ z in UpperHalfPlane.atImInfty,
      ‖thetaCuspOneTwist f delta z‖ ≤
        K * z.im ^ N * Real.exp (-b * z.im) := by
    change {z : UpperHalfPlane | ‖thetaCuspOneTwist f delta z‖ ≤
      K * z.im ^ N * Real.exp (-b * z.im)} ∈ UpperHalfPlane.atImInfty
    rw [UpperHalfPlane.atImInfty_mem]
    refine ⟨max A 1, fun z hz ↦ ?_⟩
    let w := cuspOneStripRepresentative z
    have hwim : w.im = z.im := cuspOneStripRepresentative_im z
    have hwA : A ≤ w.im := by
      rw [hwim]
      exact (le_max_left A 1).trans hz
    have hwBound := hbound w hwA
      (cuspOneStripRepresentative_re_nonneg z)
      (cuspOneStripRepresentative_re_le_one z)
    rw [hwim] at hwBound
    have hperiodicNorm :
        ‖thetaCuspOnePeriodicPart f delta w‖ =
          Real.exp (2 * Real.pi * alpha * z.im) *
            ‖thetaCuspOneScaledFun f w‖ := by
      rw [thetaCuspOnePeriodicPart_apply, norm_mul, Complex.norm_exp]
      congr 2
      dsimp only [alpha]
      norm_num [Complex.mul_re, Complex.mul_im]
      rw [hwim]
      ring_nf
      all_goals simp
    calc
      ‖thetaCuspOneTwist f delta z‖ =
          ‖thetaCuspOneTwist f delta w‖ := by
        rw [thetaCuspOneTwist_stripRepresentative f delta hepsilon z]
      _ = Real.exp (-2 * Real.pi * z.im) *
          ‖thetaCuspOnePeriodicPart f delta w‖ := by
        rw [thetaCuspOneTwist_apply, norm_mul, Function.Periodic.norm_qParam]
        simp only [div_one, UpperHalfPlane.coe_im, hwim]
      _ = Real.exp (-2 * Real.pi * z.im) *
          (Real.exp (2 * Real.pi * alpha * z.im) *
            ‖thetaCuspOneScaledFun f w‖) := by rw [hperiodicNorm]
      _ ≤ Real.exp (-2 * Real.pi * z.im) *
          (Real.exp (2 * Real.pi * alpha * z.im) * (K * z.im ^ N)) := by
        gcongr
      _ = K * z.im ^ N * Real.exp (-b * z.im) := by
        rw [show Real.exp (-2 * Real.pi * z.im) *
            (Real.exp (2 * Real.pi * alpha * z.im) * (K * z.im ^ N)) =
          K * z.im ^ N *
            (Real.exp (-2 * Real.pi * z.im) *
              Real.exp (2 * Real.pi * alpha * z.im)) by ring]
        rw [← Real.exp_add]
        dsimp only [b]
        ring_nf
  change Tendsto (thetaCuspOneTwist f delta)
    UpperHalfPlane.atImInfty (nhds 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (Filter.Eventually.of_forall fun z ↦ norm_nonneg _)
    htwistBound hdecay'

/-- The periodic part is bounded at the cusp; this is the removable-singularity conclusion
obtained by cancelling the exact `q`-decay of the one-`q` twist. -/
theorem isBoundedAtImInfty_thetaCuspOnePeriodicPart
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (delta : ℝ)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    UpperHalfPlane.IsBoundedAtImInfty (thetaCuspOnePeriodicPart f delta) := by
  have hzero := thetaCuspOneTwist_isZeroAtImInfty
    f delta hkappa htheta hepsilon
  have hdecay := hzero.exp_decay_atImInfty one_pos
    (thetaCuspOneTwist_periodic f delta hepsilon)
    (mdifferentiable_thetaCuspOneTwist f delta)
    hzero.isBoundedAtImInfty
  unfold UpperHalfPlane.IsBoundedAtImInfty Filter.BoundedAtFilter
  rw [Asymptotics.isBigO_iff] at hdecay ⊢
  rcases hdecay with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  filter_upwards [hC] with z hz
  simp only [thetaCuspOneTwist_apply, norm_mul,
    Function.Periodic.norm_qParam, UpperHalfPlane.coe_im, div_one,
    Real.norm_of_nonneg (Real.exp_pos _).le] at hz
  simp only [Pi.one_apply, norm_one, mul_one]
  have hexp : 0 < Real.exp (-2 * Real.pi * z.im) := Real.exp_pos _
  exact (mul_le_mul_iff_of_pos_left hexp).mp (by simpa [mul_comm] using hz)

/-- The periodic cusp-one function has a removable singularity at `q = 0`. -/
theorem analyticAt_cuspFunction_thetaCuspOnePeriodicPart
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (delta : ℝ)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    AnalyticAt ℂ
      (UpperHalfPlane.cuspFunction 1 (thetaCuspOnePeriodicPart f delta)) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
    (thetaCuspOnePeriodicPart_periodic f delta hepsilon)
    (mdifferentiable_thetaCuspOnePeriodicPart f delta)
    (isBoundedAtImInfty_thetaCuspOnePeriodicPart
      f delta hkappa htheta hepsilon)

/-! ## The exact `q`-expansion and cusp order -/

/-- The ordinary power series of the periodic part in the width-one local parameter. -/
def thetaCuspOneQExpansion
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (delta : ℝ) :
    PowerSeries ℂ :=
  UpperHalfPlane.qExpansion 1 (thetaCuspOnePeriodicPart f delta)

/-- Evaluation of the exact cusp-one `q`-expansion. -/
theorem hasSum_thetaCuspOneQExpansion
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (delta : ℝ)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta))
    (z : UpperHalfPlane) :
    HasSum (fun n : ℕ ↦
      (thetaCuspOneQExpansion f delta).coeff n •
        Function.Periodic.qParam 1 (z : ℂ) ^ n)
      (thetaCuspOnePeriodicPart f delta z) := by
  exact UpperHalfPlane.hasSum_qExpansion one_pos
    (thetaCuspOnePeriodicPart_periodic f delta hepsilon)
    (mdifferentiable_thetaCuspOnePeriodicPart f delta)
    (isBoundedAtImInfty_thetaCuspOnePeriodicPart
      f delta hkappa htheta hepsilon) z

private theorem exists_thetaRescaledFun_ne_zero
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) :
    ∃ z : UpperHalfPlane, thetaRescaledFun f z ≠ 0 := by
  have hfun : ∃ w : UpperHalfPlane, AutomorphicSeries.toFun f w ≠ 0 := by
    by_contra h
    push Not at h
    apply hf
    apply AutomorphicSeries.toFun_injective
    funext w
    simpa only [AutomorphicSeries.toFun_zero] using h w
  obtain ⟨w, hw⟩ := hfun
  refine ⟨thetaDouble w, ?_⟩
  simpa [thetaRescaledFun] using hw

private theorem exists_thetaCuspOneRawPullback_ne_zero
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) :
    ∃ z : UpperHalfPlane, thetaCuspOneRawPullback f z ≠ 0 := by
  obtain ⟨w, hw⟩ := exists_thetaRescaledFun_ne_zero f hf
  refine ⟨sigmaOne⁻¹ • w, ?_⟩
  unfold thetaCuspOneRawPullback
  rw [← mul_smul, mul_inv_cancel, one_smul]
  exact hw

/-- A nonzero automorphic series has a nonzero periodic cusp-one function. -/
theorem thetaCuspOnePeriodicPart_ne_zero
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta : ℝ) :
    thetaCuspOnePeriodicPart f delta ≠ 0 := by
  obtain ⟨z, hz⟩ := exists_thetaCuspOneRawPullback_ne_zero f hf
  intro hzero
  have hzeroz := congrFun hzero z
  have hscaled : thetaCuspOneScaledFun f z ≠ 0 :=
    mul_ne_zero (cuspOneWeightFactor_ne_zero kappa z) hz
  have hexp : Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I *
      thetaCuspOneExponent kappa theta delta) * (z : ℂ)) ≠ 0 :=
    Complex.exp_ne_zero _
  exact (mul_ne_zero hexp hscaled) (by simpa [thetaCuspOnePeriodicPart] using hzeroz)

/-- The cusp-one power series is nonzero whenever the original coefficient-level form is. -/
theorem thetaCuspOneQExpansion_ne_zero
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    thetaCuspOneQExpansion f delta ≠ 0 := by
  intro hzero
  have hfunzero : thetaCuspOnePeriodicPart f delta = 0 :=
    (UpperHalfPlane.qExpansion_eq_zero_iff one_pos
      (thetaCuspOnePeriodicPart_periodic f delta hepsilon)
      (mdifferentiable_thetaCuspOnePeriodicPart f delta)
      (isBoundedAtImInfty_thetaCuspOnePeriodicPart
        f delta hkappa htheta hepsilon)).mp hzero
  exact (thetaCuspOnePeriodicPart_ne_zero f hf delta) hfunzero

/-- The first integral exponent after the canonical fractional cusp shift. -/
def thetaCuspOneLeadingIndex
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (delta : ℝ) : ℕ :=
  (thetaCuspOneQExpansion f delta).order.toNat

/-- The coefficient at the leading cusp-one index. -/
def thetaCuspOneLeadingCoefficient
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (delta : ℝ) : ℂ :=
  (thetaCuspOneQExpansion f delta).coeff (thetaCuspOneLeadingIndex f delta)

theorem thetaCuspOneLeadingCoefficient_ne_zero
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    thetaCuspOneLeadingCoefficient f delta ≠ 0 := by
  exact PowerSeries.coeff_order
    (thetaCuspOneQExpansion_ne_zero f hf delta hkappa htheta hepsilon)

theorem thetaCuspOneQExpansion_coeff_eq_zero_of_lt
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (delta : ℝ)
    {n : ℕ} (hn : n < thetaCuspOneLeadingIndex f delta) :
    (thetaCuspOneQExpansion f delta).coeff n = 0 :=
  PowerSeries.coeff_of_lt_order_toNat n hn

/-- The formal power-series order is exactly the named leading index. -/
theorem thetaCuspOneQExpansion_order_eq
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    (thetaCuspOneQExpansion f delta).order = thetaCuspOneLeadingIndex f delta := by
  exact (PowerSeries.order_eq_nat).2 ⟨
    thetaCuspOneLeadingCoefficient_ne_zero f hf delta hkappa htheta hepsilon,
    fun n hn ↦ thetaCuspOneQExpansion_coeff_eq_zero_of_lt f delta hn⟩

/-- The exact real order at the cusp `1`: canonical fractional exponent plus the first
nonzero integral `q`-index. -/
def thetaCuspOneOrder
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (delta : ℝ) : ℝ :=
  thetaCuspOneExponent kappa theta delta + thetaCuspOneLeadingIndex f delta

theorem thetaCuspOneOrder_nonneg
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (delta : ℝ) :
    0 ≤ thetaCuspOneOrder f delta :=
  add_nonneg (thetaCuspOneExponent_nonneg kappa theta delta)
    (Nat.cast_nonneg _)

/-- The exact leading exponent in the cusp-one expansion, exposed in the form used by the
valence equality. -/
theorem thetaCuspOneOrder_eq
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (delta : ℝ) :
    thetaCuspOneOrder f delta =
      Int.fract (kappa / 4 - theta + delta) + thetaCuspOneLeadingIndex f delta :=
  rfl

end

end MeyerProblem.Appendix
