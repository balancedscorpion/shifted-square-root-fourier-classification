import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import MeyerProblem.Eta.GeneralizedProduct
import MeyerProblem.Modular.Gamma0Four

/-!
# Branch-controlled real-weight automorphy on `Γ₀(4)`

The generalized eta product has arbitrary real weight, so its denominator power must be formed
from a holomorphic logarithm rather than an integer power.  This file packages such logarithms
together with their unitary multipliers and exact transformation laws.

The construction is deliberately witness-level.  Logarithms compose by an explicit sum, but a
logarithm selected independently by classical choice need not satisfy that sum as an equality.
In fact a strict logarithmic cocycle on the `SL(2, ℤ)` lift of `Γ₀(4)` is impossible: the
central element `-1` fixes the upper half-plane, squares to `1`, and has denominator `-1`.  The
theorem `no_strict_gamma0Four_log_cocycle` records this obstruction.  The coherent object is
therefore `RealWeightAutomorphyData`, whose named composition and inversion laws retain the branch
and compensating unitary multiplier together.
-/

namespace MeyerProblem

noncomputable section

open Matrix Matrix.SpecialLinearGroup
open scoped Manifold MatrixGroups

namespace Modular

/-- The usual denominator `c z + d` for an integral special-linear matrix. -/
def slDenom (γ : SL(2, ℤ)) (z : UpperHalfPlane) : ℂ :=
  UpperHalfPlane.denom (toRealGL γ) z

@[simp]
theorem slDenom_apply (γ : SL(2, ℤ)) (z : UpperHalfPlane) :
    slDenom γ z = (γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ) := by
  simp [slDenom, UpperHalfPlane.denom, toRealGL]

theorem slDenom_ne_zero (γ : SL(2, ℤ)) (z : UpperHalfPlane) : slDenom γ z ≠ 0 :=
  UpperHalfPlane.denom_ne_zero (toRealGL γ) z

private theorem toRealGL_mul (γ δ : SL(2, ℤ)) :
    toRealGL (γ * δ) = toRealGL γ * toRealGL δ := by
  apply GeneralLinearGroup.ext
  intro i j
  simp [toRealGL, Matrix.mul_apply]

/-- The denominator is a multiplicative cocycle for the special-linear action. -/
theorem slDenom_mul (γ δ : SL(2, ℤ)) (z : UpperHalfPlane) :
    slDenom (γ * δ) z = slDenom γ (δ • z) * slDenom δ z := by
  change UpperHalfPlane.denom (toRealGL (γ * δ)) z = _
  rw [toRealGL_mul, UpperHalfPlane.denom_cocycle_σ]
  simp [UpperHalfPlane.σ, toRealGL, slDenom]

@[simp]
theorem slDenom_one (z : UpperHalfPlane) : slDenom 1 z = 1 := by
  simp [slDenom_apply]

@[simp]
theorem slDenom_T (z : UpperHalfPlane) : slDenom T z = 1 := by
  simp [slDenom_apply]

@[simp]
theorem slDenom_U (z : UpperHalfPlane) : slDenom U z = 1 - 4 * (z : ℂ) := by
  simp [slDenom_apply]
  ring

@[simp]
theorem slDenom_negOne (z : UpperHalfPlane) : slDenom (-1 : SL(2, ℤ)) z = -1 := by
  simp [slDenom_apply]

/-- There is no strict choice of denominator logarithms on the `SL(2, ℤ)` lift of `Γ₀(4)`
that satisfies an additive group cocycle.  The obstruction is the central lift `-1`: the identity
cocycle law forces `L₁ = 0`, while `(-1)² = 1` and the trivial action force `L₋₁ = 0`,
contradicting `exp L₋₁ = -1`.  Branch-coherent automorphy must consequently retain its
central multiplier, as `RealWeightAutomorphyData` does below. -/
theorem no_strict_gamma0Four_log_cocycle :
    ¬ ∃ L : Gamma0Four → UpperHalfPlane → ℂ,
      (∀ γ z, Complex.exp (L γ z) = slDenom (γ : SL(2, ℤ)) z) ∧
      (∀ γ δ z, L (γ * δ) z = L γ ((δ : SL(2, ℤ)) • z) + L δ z) := by
  rintro ⟨L, hExp, hCocycle⟩
  let z : UpperHalfPlane := UpperHalfPlane.I
  let m : Gamma0Four := ⟨-1, negOne_mem_Gamma0Four⟩
  have hId := hCocycle 1 1 z
  have hOneAction : (((1 : Gamma0Four) : SL(2, ℤ)) • z) = z := by simp
  rw [one_mul, hOneAction] at hId
  have hL1 : L 1 z = 0 := by
    linear_combination -hId
  have hm : m * m = 1 := by
    apply Subtype.ext
    simp [m]
  have hmAction : ((m : SL(2, ℤ)) • z) = z := by
    change (-1 : SL(2, ℤ)) • z = z
    exact negOne_smul_upperHalfPlane z
  have hNeg := hCocycle m m z
  rw [hm, hmAction, hL1] at hNeg
  have hLNeg : L m z = 0 := add_self_eq_zero.mp hNeg.symm
  have h := hExp m z
  change Complex.exp (L m z) = slDenom (-1 : SL(2, ℤ)) z at h
  rw [hLNeg, Complex.exp_zero, slDenom_negOne] at h
  norm_num at h

/-- Every integral special-linear transformation acts holomorphically on the upper half-plane. -/
theorem mdifferentiable_sl_smul (γ : SL(2, ℤ)) :
    MDiff (fun z : UpperHalfPlane ↦ γ • z) := by
  change MDiff (fun z : UpperHalfPlane ↦ toRealGL γ • z)
  exact UpperHalfPlane.mdifferentiable_smul (by simp [toRealGL])

/-- The unitary multiplier occurring in the translation law. -/
def translationMultiplier (theta : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * theta)

@[simp]
theorem norm_translationMultiplier (theta : ℝ) :
    ‖translationMultiplier theta‖ = 1 := by
  rw [translationMultiplier, Complex.norm_exp]
  simp [Complex.mul_re]

private theorem W4_eq_frickeFour (z : UpperHalfPlane) :
    W4 z = Eta.frickeFour z := by
  apply UpperHalfPlane.ext
  simp [W4_coe, Eta.frickeFour_coe, W4Complex]

/-- Fricke law rewritten using the concrete `W4` action. -/
theorem generalizedEtaProduct_W4 (kappa theta : ℝ) (z : UpperHalfPlane) :
    Eta.generalizedEtaProduct kappa theta (W4 z) =
      rightHalfPower (upperToRightHalfPlane z) kappa *
        Eta.generalizedEtaProduct kappa theta z := by
  rw [W4_eq_frickeFour]
  exact Eta.generalizedEtaProduct_frickeFour kappa theta z

/-- The first right-half-plane factor generated by the outer Fricke transformation in
`U = W4 ∘ T ∘ W4`. -/
def uFrickeFactor (z : UpperHalfPlane) : ℂ :=
  upperToRightHalfPlane (T • W4 z)

theorem uFrickeFactor_mem_rightHalfPlane (z : UpperHalfPlane) :
    uFrickeFactor z ∈ rightHalfPlaneSet :=
  upperToRightHalfPlane_mem (T • W4 z)

/-- The logarithm branch for the `U` denominator obtained by adding the two Fricke logarithms. -/
def uBranchLog (z : UpperHalfPlane) : ℂ :=
  LogR (uFrickeFactor z) + LogR (upperToRightHalfPlane z)

/-- The Fricke-derived branch exponentiates to the exact `U` denominator. -/
@[simp]
theorem exp_uBranchLog (z : UpperHalfPlane) :
    Complex.exp (uBranchLog z) = 1 - 4 * (z : ℂ) := by
  rw [uBranchLog, Complex.exp_add]
  simp only [uFrickeFactor]
  rw [exp_LogR (upperToRightHalfPlane_mem (T • W4 z)),
    exp_LogR (upperToRightHalfPlane_mem z)]
  simp only [upperToRightHalfPlane, coe_T_smul, W4_coe, TComplex, W4Complex]
  field_simp [z.ne_zero]
  rw [Complex.I_sq]
  ring

private theorem mdifferentiable_log_upperToRightHalfPlane :
    MDiff (fun z : UpperHalfPlane ↦ LogR (upperToRightHalfPlane z)) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro w hw
  change 0 < w.im at hw
  have hmem : -2 * Complex.I * w ∈ rightHalfPlaneSet := by
    rw [mem_rightHalfPlaneSet_iff]
    simp [Complex.mul_re]
    linarith
  have hd : DifferentiableAt ℂ (fun q : ℂ ↦ LogR (-2 * Complex.I * q)) w := by
    exact (Complex.differentiableAt_log (rightHalfPlaneSet_subset_slitPlane hmem)).comp w
      (by fun_prop)
  refine hd.differentiableWithinAt.congr ?_ ?_
  · intro q hq
    simp only [Function.comp_apply, upperToRightHalfPlane]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hq]
  · simp only [Function.comp_apply, upperToRightHalfPlane]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]

private theorem mdifferentiable_log_uFrickeFactor :
    MDiff (fun z : UpperHalfPlane ↦ LogR (uFrickeFactor z)) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro w hw
  change 0 < w.im at hw
  have hw0 : w ≠ 0 := UpperHalfPlane.ne_zero ⟨w, hw⟩
  let F : ℂ → ℂ := fun q ↦ -2 * Complex.I * (-1 / (4 * q) + 1)
  have hw4im : 0 < (-1 / (4 * w)).im := by
    let z : UpperHalfPlane := ⟨w, hw⟩
    have him : (W4 z).im = (-1 / (4 * w)).im := by
      rw [← UpperHalfPlane.coe_im, W4_coe]
      rfl
    rw [← him]
    exact (W4 z).im_pos
  have hmem : F w ∈ rightHalfPlaneSet := by
    rw [mem_rightHalfPlaneSet_iff]
    dsimp [F]
    simp [Complex.mul_re]
    linarith
  have h4w : (4 : ℂ) * w ≠ 0 := mul_ne_zero (by norm_num) hw0
  have hF : DifferentiableAt ℂ F w := by
    dsimp [F]
    fun_prop
  have hd : DifferentiableAt ℂ (fun q ↦ LogR (F q)) w := by
    exact (Complex.differentiableAt_log (rightHalfPlaneSet_subset_slitPlane hmem)).comp w hF
  refine hd.differentiableWithinAt.congr ?_ ?_
  · intro q hq
    simp only [Function.comp_apply, uFrickeFactor, F, upperToRightHalfPlane, coe_T_smul,
      W4_coe, TComplex, W4Complex]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hq]
  · simp only [Function.comp_apply, uFrickeFactor, F, upperToRightHalfPlane, coe_T_smul,
      W4_coe, TComplex, W4Complex]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]

/-- Holomorphy of the selected `U` logarithm branch. -/
theorem mdifferentiable_uBranchLog : MDiff uBranchLog := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact (UpperHalfPlane.mdifferentiable_iff.mp mdifferentiable_log_uFrickeFactor).add
    (UpperHalfPlane.mdifferentiable_iff.mp mdifferentiable_log_upperToRightHalfPlane)

/-- Exact `U` transformation, derived from `U = W4 ∘ T ∘ W4`. -/
theorem generalizedEtaProduct_U (kappa theta : ℝ) (z : UpperHalfPlane) :
    Eta.generalizedEtaProduct kappa theta (U • z) =
      translationMultiplier theta * Complex.exp ((kappa : ℂ) * uBranchLog z) *
        Eta.generalizedEtaProduct kappa theta z := by
  calc
    Eta.generalizedEtaProduct kappa theta (U • z) =
        Eta.generalizedEtaProduct kappa theta (W4 (T • W4 z)) := by
          rw [U_smul_eq_W4_T_W4]
    _ = rightHalfPower (upperToRightHalfPlane (T • W4 z)) kappa *
          Eta.generalizedEtaProduct kappa theta (T • W4 z) :=
      generalizedEtaProduct_W4 kappa theta _
    _ = rightHalfPower (upperToRightHalfPlane (T • W4 z)) kappa *
          (translationMultiplier theta * Eta.generalizedEtaProduct kappa theta (W4 z)) := by
      rw [T_smul, Eta.generalizedEtaProduct_vadd_one]
      rfl
    _ = translationMultiplier theta * Complex.exp ((kappa : ℂ) * uBranchLog z) *
          Eta.generalizedEtaProduct kappa theta z := by
      rw [generalizedEtaProduct_W4]
      simp only [rightHalfPower, uBranchLog, uFrickeFactor]
      rw [mul_add, Complex.exp_add]
      ring

/-- Branch-controlled automorphy data for one matrix.  The logarithm, its exponential, the
unitary multiplier, and the exact transformation law are retained together so that composition
does not lose branch information. -/
structure RealWeightAutomorphyData (kappa theta : ℝ) (γ : SL(2, ℤ)) where
  /-- Selected holomorphic logarithm of the automorphy denominator. -/
  logFactor : UpperHalfPlane → ℂ
  holomorphic_logFactor : MDiff logFactor
  exp_logFactor : ∀ z, Complex.exp (logFactor z) = slDenom γ z
  /-- Unitary multiplier compensating for the selected logarithm branch. -/
  multiplier : ℂ
  norm_multiplier : ‖multiplier‖ = 1
  transformation : ∀ z,
    Eta.generalizedEtaProduct kappa theta (γ • z) =
      multiplier * Complex.exp ((kappa : ℂ) * logFactor z) *
        Eta.generalizedEtaProduct kappa theta z

namespace RealWeightAutomorphyData

private theorem mdifferentiable_const (c : ℂ) :
    MDiff (fun _ : UpperHalfPlane ↦ c) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  fun_prop

/-- Automorphy data for the identity matrix. -/
def identity (kappa theta : ℝ) : RealWeightAutomorphyData kappa theta 1 where
  logFactor := fun _ ↦ 0
  holomorphic_logFactor := mdifferentiable_const 0
  exp_logFactor := by simp
  multiplier := 1
  norm_multiplier := by simp
  transformation := by simp

/-- Automorphy data for the translation generator. -/
def ofT (kappa theta : ℝ) : RealWeightAutomorphyData kappa theta T where
  logFactor := fun _ ↦ 0
  holomorphic_logFactor := mdifferentiable_const 0
  exp_logFactor := by simp
  multiplier := translationMultiplier theta
  norm_multiplier := norm_translationMultiplier theta
  transformation := by
    intro z
    rw [T_smul, Eta.generalizedEtaProduct_vadd_one]
    rw [show (kappa : ℂ) * 0 = 0 by ring, Complex.exp_zero, mul_one]
    rfl

/-- Automorphy data for the lower-unipotent generator, using `uBranchLog`. -/
def ofU (kappa theta : ℝ) : RealWeightAutomorphyData kappa theta U where
  logFactor := uBranchLog
  holomorphic_logFactor := mdifferentiable_uBranchLog
  exp_logFactor := by
    intro z
    rw [exp_uBranchLog, slDenom_U]
  multiplier := translationMultiplier theta
  norm_multiplier := norm_translationMultiplier theta
  transformation := generalizedEtaProduct_U kappa theta

/-- A constant logarithm of the denominator of the central matrix `-1`. -/
def negOneLog (_ : UpperHalfPlane) : ℂ :=
  (Real.pi : ℂ) * Complex.I

/-- The compensating unitary multiplier for the central matrix at real weight `kappa`. -/
def negOneMultiplier (kappa : ℝ) : ℂ :=
  Complex.exp (-((kappa : ℂ) * (Real.pi : ℂ) * Complex.I))

@[simp]
theorem norm_negOneMultiplier (kappa : ℝ) : ‖negOneMultiplier kappa‖ = 1 := by
  rw [negOneMultiplier, Complex.norm_exp]
  simp [Complex.mul_re]

/-- Automorphy data for the central matrix `-1`. -/
def ofNegOne (kappa theta : ℝ) : RealWeightAutomorphyData kappa theta (-1) where
  logFactor := negOneLog
  holomorphic_logFactor := mdifferentiable_const _
  exp_logFactor := by
    intro z
    rw [negOneLog, Complex.exp_pi_mul_I, slDenom_negOne]
  multiplier := negOneMultiplier kappa
  norm_multiplier := norm_negOneMultiplier kappa
  transformation := by
    intro z
    rw [negOne_smul_upperHalfPlane]
    change Eta.generalizedEtaProduct kappa theta z =
      Complex.exp (-((kappa : ℂ) * (Real.pi : ℂ) * Complex.I)) *
        Complex.exp ((kappa : ℂ) * ((Real.pi : ℂ) * Complex.I)) *
          Eta.generalizedEtaProduct kappa theta z
    rw [← Complex.exp_add]
    have hzero :
        -((kappa : ℂ) * (Real.pi : ℂ) * Complex.I) +
          (kappa : ℂ) * ((Real.pi : ℂ) * Complex.I) = 0 := by
      ring
    rw [hzero, Complex.exp_zero, one_mul]

private theorem mdifferentiable_add {f g : UpperHalfPlane → ℂ}
    (hf : MDiff f) (hg : MDiff g) : MDiff (fun z ↦ f z + g z) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact (UpperHalfPlane.mdifferentiable_iff.mp hf).add
    (UpperHalfPlane.mdifferentiable_iff.mp hg)

private theorem mdifferentiable_neg {f : UpperHalfPlane → ℂ}
    (hf : MDiff f) : MDiff (fun z ↦ -f z) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact (UpperHalfPlane.mdifferentiable_iff.mp hf).neg

/-- Composition of branch-controlled automorphy data.  The logarithm is the genuine cocycle sum
`L_γ (δ z) + L_δ z`. -/
def comp {kappa theta : ℝ} {γ δ : SL(2, ℤ)}
    (A : RealWeightAutomorphyData kappa theta γ)
    (B : RealWeightAutomorphyData kappa theta δ) :
    RealWeightAutomorphyData kappa theta (γ * δ) where
  logFactor := fun z ↦ A.logFactor (δ • z) + B.logFactor z
  holomorphic_logFactor := by
    apply mdifferentiable_add
    · simpa only [Function.comp_def] using
        A.holomorphic_logFactor.comp (mdifferentiable_sl_smul δ)
    · exact B.holomorphic_logFactor
  exp_logFactor := by
    intro z
    rw [Complex.exp_add, A.exp_logFactor, B.exp_logFactor, slDenom_mul]
  multiplier := A.multiplier * B.multiplier
  norm_multiplier := by
    rw [norm_mul, A.norm_multiplier, B.norm_multiplier, mul_one]
  transformation := by
    intro z
    rw [mul_smul, A.transformation, B.transformation]
    rw [mul_add, Complex.exp_add]
    ring

/-- The composed witness carries the genuine additive logarithmic cocycle sum. -/
@[simp]
theorem comp_logFactor {kappa theta : ℝ} {γ δ : SL(2, ℤ)}
    (A : RealWeightAutomorphyData kappa theta γ)
    (B : RealWeightAutomorphyData kappa theta δ) (z : UpperHalfPlane) :
    (A.comp B).logFactor z = A.logFactor (δ • z) + B.logFactor z :=
  rfl

/-- Multipliers multiply under composition of branch-coherent witnesses. -/
@[simp]
theorem comp_multiplier {kappa theta : ℝ} {γ δ : SL(2, ℤ)}
    (A : RealWeightAutomorphyData kappa theta γ)
    (B : RealWeightAutomorphyData kappa theta δ) :
    (A.comp B).multiplier = A.multiplier * B.multiplier :=
  rfl

/-- Inversion of branch-controlled automorphy data. -/
def inv {kappa theta : ℝ} {γ : SL(2, ℤ)}
    (A : RealWeightAutomorphyData kappa theta γ) :
    RealWeightAutomorphyData kappa theta γ⁻¹ where
  logFactor := fun z ↦ -A.logFactor (γ⁻¹ • z)
  holomorphic_logFactor := by
    apply mdifferentiable_neg
    simpa only [Function.comp_def] using
      A.holomorphic_logFactor.comp (mdifferentiable_sl_smul γ⁻¹)
  exp_logFactor := by
    intro z
    rw [Complex.exp_neg, A.exp_logFactor]
    have hcoc : slDenom γ (γ⁻¹ • z) * slDenom γ⁻¹ z = 1 := by
      simpa using (slDenom_mul γ γ⁻¹ z).symm
    exact inv_eq_of_mul_eq_one_right hcoc
  multiplier := A.multiplier⁻¹
  norm_multiplier := by
    rw [norm_inv, A.norm_multiplier, inv_one]
  transformation := by
    intro z
    have hμ : A.multiplier ≠ 0 := by
      intro hzero
      have hnorm := A.norm_multiplier
      rw [hzero, norm_zero] at hnorm
      norm_num at hnorm
    let X : ℂ := (kappa : ℂ) * A.logFactor (γ⁻¹ • z)
    have hfactor : A.multiplier * Complex.exp X ≠ 0 :=
      mul_ne_zero hμ (Complex.exp_ne_zero X)
    have ht := A.transformation (γ⁻¹ • z)
    rw [smul_inv_smul] at ht
    calc
      Eta.generalizedEtaProduct kappa theta (γ⁻¹ • z) =
          (A.multiplier * Complex.exp X)⁻¹ *
            (A.multiplier * Complex.exp X *
              Eta.generalizedEtaProduct kappa theta (γ⁻¹ • z)) := by
        rw [inv_mul_cancel_left₀ hfactor]
      _ = (A.multiplier * Complex.exp X)⁻¹ *
          Eta.generalizedEtaProduct kappa theta z := by rw [← ht]
      _ = A.multiplier⁻¹ *
          Complex.exp ((kappa : ℂ) * (-A.logFactor (γ⁻¹ • z))) *
            Eta.generalizedEtaProduct kappa theta z := by
        have hinv :
            (A.multiplier * Complex.exp X)⁻¹ = A.multiplier⁻¹ *
              Complex.exp ((kappa : ℂ) * (-A.logFactor (γ⁻¹ • z))) := by
          calc
            _ = (Complex.exp X)⁻¹ * A.multiplier⁻¹ := mul_inv_rev _ _
            _ = A.multiplier⁻¹ * Complex.exp (-X) := by
              rw [← Complex.exp_neg]
              ring
            _ = _ := by
              congr 2
              simp only [X]
              ring
        rw [hinv]

/-- The inverse witness uses the negative pullback of the original logarithm. -/
@[simp]
theorem inv_logFactor {kappa theta : ℝ} {γ : SL(2, ℤ)}
    (A : RealWeightAutomorphyData kappa theta γ) (z : UpperHalfPlane) :
    A.inv.logFactor z = -A.logFactor (γ⁻¹ • z) :=
  rfl

/-- The inverse witness carries the inverse unitary multiplier. -/
@[simp]
theorem inv_multiplier {kappa theta : ℝ} {γ : SL(2, ℤ)}
    (A : RealWeightAutomorphyData kappa theta γ) :
    A.inv.multiplier = A.multiplier⁻¹ :=
  rfl

theorem multiplier_ne_zero {kappa theta : ℝ} {γ : SL(2, ℤ)}
    (A : RealWeightAutomorphyData kappa theta γ) : A.multiplier ≠ 0 := by
  intro hzero
  have hnorm := A.norm_multiplier
  rw [hzero, norm_zero] at hnorm
  norm_num at hnorm

/-- The norm of the branch power depends only on the denominator, not on the chosen logarithm. -/
theorem norm_powerFactor {kappa theta : ℝ} {γ : SL(2, ℤ)}
    (A : RealWeightAutomorphyData kappa theta γ) (z : UpperHalfPlane) :
    ‖Complex.exp ((kappa : ℂ) * A.logFactor z)‖ = ‖slDenom γ z‖ ^ kappa := by
  have hjpos : 0 < ‖slDenom γ z‖ := norm_pos_iff.mpr (slDenom_ne_zero γ z)
  have hexp : Real.exp (A.logFactor z).re = ‖slDenom γ z‖ := by
    rw [← Complex.norm_exp, A.exp_logFactor]
  have hre : (A.logFactor z).re = Real.log ‖slDenom γ z‖ := by
    rw [← hexp, Real.log_exp]
  rw [Complex.norm_exp, Real.rpow_def_of_pos hjpos]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hre]
  congr 1
  ring

/-- Absolute-value form of the automorphy law. -/
theorem norm_transformation {kappa theta : ℝ} {γ : SL(2, ℤ)}
    (A : RealWeightAutomorphyData kappa theta γ) (z : UpperHalfPlane) :
    ‖Eta.generalizedEtaProduct kappa theta (γ • z)‖ =
      ‖slDenom γ z‖ ^ kappa * ‖Eta.generalizedEtaProduct kappa theta z‖ := by
  rw [A.transformation, norm_mul, norm_mul, A.norm_multiplier, A.norm_powerFactor, one_mul]

end RealWeightAutomorphyData

/-- Matrices for which branch-controlled real-weight automorphy data have been constructed. -/
def realWeightAutomorphySubgroup (kappa theta : ℝ) : Subgroup SL(2, ℤ) where
  carrier := {γ | Nonempty (RealWeightAutomorphyData kappa theta γ)}
  one_mem' := ⟨RealWeightAutomorphyData.identity kappa theta⟩
  mul_mem' := by
    rintro γ δ ⟨A⟩ ⟨B⟩
    exact ⟨A.comp B⟩
  inv_mem' := by
    rintro γ ⟨A⟩
    exact ⟨A.inv⟩

/-- Every matrix in `Γ₀(4)` admits coherent branch-controlled automorphy data. -/
theorem nonempty_realWeightAutomorphyData (kappa theta : ℝ) (γ : SL(2, ℤ))
    (hγ : γ ∈ Gamma0Four) : Nonempty (RealWeightAutomorphyData kappa theta γ) := by
  have hclosure : γ ∈ Subgroup.closure {T, U, (-1 : SL(2, ℤ))} := by
    rw [← Gamma0Four_eq_closure_generators]
    exact hγ
  have hle : Subgroup.closure {T, U, (-1 : SL(2, ℤ))} ≤
      realWeightAutomorphySubgroup kappa theta := by
    rw [Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨RealWeightAutomorphyData.ofT kappa theta⟩
    · exact ⟨RealWeightAutomorphyData.ofU kappa theta⟩
    · exact ⟨RealWeightAutomorphyData.ofNegOne kappa theta⟩
  exact hle hclosure

/-- A selected branch-controlled data package for an element of `Γ₀(4)`. -/
def selectedRealWeightAutomorphyData (kappa theta : ℝ) (γ : Gamma0Four) :
    RealWeightAutomorphyData kappa theta (γ : SL(2, ℤ)) :=
  Classical.choice (nonempty_realWeightAutomorphyData kappa theta γ γ.property)

/-- The logarithm carried by the selected automorphy data. -/
def selectedAutomorphyLog (kappa theta : ℝ) (γ : Gamma0Four) :
    UpperHalfPlane → ℂ :=
  (selectedRealWeightAutomorphyData kappa theta γ).logFactor

/-- The unitary multiplier carried by the selected automorphy data. -/
def selectedAutomorphyMultiplier (kappa theta : ℝ) (γ : Gamma0Four) : ℂ :=
  (selectedRealWeightAutomorphyData kappa theta γ).multiplier

theorem mdifferentiable_selectedAutomorphyLog (kappa theta : ℝ) (γ : Gamma0Four) :
    MDiff (selectedAutomorphyLog kappa theta γ) :=
  (selectedRealWeightAutomorphyData kappa theta γ).holomorphic_logFactor

@[simp]
theorem exp_selectedAutomorphyLog (kappa theta : ℝ) (γ : Gamma0Four)
    (z : UpperHalfPlane) :
    Complex.exp (selectedAutomorphyLog kappa theta γ z) = slDenom γ z :=
  (selectedRealWeightAutomorphyData kappa theta γ).exp_logFactor z

@[simp]
theorem norm_selectedAutomorphyMultiplier (kappa theta : ℝ) (γ : Gamma0Four) :
    ‖selectedAutomorphyMultiplier kappa theta γ‖ = 1 :=
  (selectedRealWeightAutomorphyData kappa theta γ).norm_multiplier

/-- Full selected automorphy law on `Γ₀(4)`. -/
theorem generalizedEtaProduct_Gamma0Four (kappa theta : ℝ) (γ : Gamma0Four)
    (z : UpperHalfPlane) :
    Eta.generalizedEtaProduct kappa theta ((γ : SL(2, ℤ)) • z) =
      selectedAutomorphyMultiplier kappa theta γ *
        Complex.exp ((kappa : ℂ) * selectedAutomorphyLog kappa theta γ z) *
          Eta.generalizedEtaProduct kappa theta z :=
  (selectedRealWeightAutomorphyData kappa theta γ).transformation z

/-- Norm-factor form of the selected automorphy law. -/
theorem norm_generalizedEtaProduct_Gamma0Four (kappa theta : ℝ) (γ : Gamma0Four)
    (z : UpperHalfPlane) :
    ‖Eta.generalizedEtaProduct kappa theta ((γ : SL(2, ℤ)) • z)‖ =
      ‖slDenom γ z‖ ^ kappa * ‖Eta.generalizedEtaProduct kappa theta z‖ :=
  (selectedRealWeightAutomorphyData kappa theta γ).norm_transformation z

end Modular

end


end MeyerProblem
