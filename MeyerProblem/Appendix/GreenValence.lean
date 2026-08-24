import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Meromorphic.Divisor
import MeyerProblem.Appendix.Valence

/-!
# Analytic prerequisites for the theta-group Green calculation

This module develops the local analytic input to the Green/valence argument independently of the
principal classification.  The rescaled automorphic series is extended to the complex plane, is
proved analytic on the upper half-plane, and is equipped with its genuine analytic zero order.
Away from its zeros, the logarithm of its norm is harmonic, which is the regular part of the
Poincare--Lelong calculation used in the paper.  For negative Fricke sign, the analytic order at
the elliptic point `i` is proved to be at least one.

No theorem in this local-prerequisite module asserts the valence equality.  The completed global
proof is supplied later by `ThetaValenceFormula`, using Tau Ceti's boundary-tolerant argument
principle on the explicit six-piece contour.  The regular Laplacian results here additionally
document the starting point for a possible second proof by a direct Green formula.
-/

namespace MeyerProblem.Appendix

noncomputable section

open Complex Filter InnerProductSpace Set Topology
open scoped ENat InnerProductSpace Manifold MatrixGroups UpperHalfPlane

/-! ## Complex-plane extension and holomorphy -/

/-- The complex-plane extension of the theta-rescaled automorphic series `Z ↦ F(Z / 2)`.
Only its restriction to the upper half-plane is used analytically. -/
def thetaComplexRescaledFun {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (z : ℂ) : ℂ :=
  AutomorphicSeries.toComplexFun f (z / 2)

/-- Restricting the complex-plane extension recovers `thetaRescaledFun`. -/
@[simp]
theorem thetaComplexRescaledFun_coe {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) :
    thetaComplexRescaledFun f (z : ℂ) = thetaRescaledFun f z :=
  rfl

/-- Division by two preserves the complex upper half-plane. -/
theorem div_two_mem_upperHalfPlaneSet {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    z / 2 ∈ UpperHalfPlane.upperHalfPlaneSet := by
  simpa using div_pos hz (by norm_num : (0 : ℝ) < 2)

/-- The complex extension of the rescaled series is holomorphic on the upper half-plane. -/
theorem differentiableOn_thetaComplexRescaledFun
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) :
    DifferentiableOn ℂ (thetaComplexRescaledFun f)
      UpperHalfPlane.upperHalfPlaneSet := by
  intro z hz
  exact (AutomorphicSeries.differentiableOn_toComplexFun f
    (z / 2) (div_two_mem_upperHalfPlaneSet hz)).comp z (by fun_prop)
    (fun _ h ↦ div_two_mem_upperHalfPlaneSet h)

/-- Analytic-neighborhood form of holomorphy, suitable for analytic zero orders. -/
theorem analyticOnNhd_thetaComplexRescaledFun
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) :
    AnalyticOnNhd ℂ (thetaComplexRescaledFun f)
      UpperHalfPlane.upperHalfPlaneSet :=
  (differentiableOn_thetaComplexRescaledFun f).analyticOnNhd
    UpperHalfPlane.isOpen_upperHalfPlaneSet

/-- The rescaled upper-half-plane function is holomorphic as a complex-manifold map. -/
theorem mdifferentiable_thetaRescaledFun
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) :
    MDiff (thetaRescaledFun f) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine (differentiableOn_thetaComplexRescaledFun f).congr ?_
  intro z hz
  simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  exact (thetaComplexRescaledFun_coe f ⟨z, hz⟩).symm

/-! ## Genuine interior zero orders -/

/-- A nonzero coefficient-level automorphic series has a nonzero value after theta rescaling.
This rules out infinite analytic order without importing the principal rigidity theorem. -/
theorem exists_thetaComplexRescaledFun_ne_zero_of_ne_zero
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) :
    ∃ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      thetaComplexRescaledFun f z ≠ 0 := by
  by_contra h
  push Not at h
  apply hf
  apply AutomorphicSeries.toFun_injective
  funext z
  have hz := h (thetaDouble z : ℂ) (thetaDouble z).im_pos
  rw [thetaComplexRescaledFun_coe] at hz
  change AutomorphicSeries.toFun f z = AutomorphicSeries.toFun 0 z
  simpa only [thetaRescaledFun, thetaHalf_thetaDouble,
    AutomorphicSeries.toFun_zero] using hz

/-- The analytic order of a nonzero rescaled series is finite at every interior point. -/
theorem analyticOrderAt_thetaComplexRescaledFun_ne_top
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (z : UpperHalfPlane) :
    analyticOrderAt (thetaComplexRescaledFun f) (z : ℂ) ≠ ⊤ := by
  obtain ⟨w, hw, hwne⟩ := exists_thetaComplexRescaledFun_ne_zero_of_ne_zero f hf
  have horderw : analyticOrderAt (thetaComplexRescaledFun f) w = 0 :=
    (analyticOnNhd_thetaComplexRescaledFun f w hw).analyticOrderAt_eq_zero.mpr hwne
  exact (analyticOnNhd_thetaComplexRescaledFun f).analyticOrderAt_ne_top_of_isPreconnected
    (Complex.isConnected_of_upperHalfPlane subset_rfl (by grind)).isPreconnected
    hw z.im_pos (by simp [horderw])

/-- The genuine finite analytic zero order of a nonzero theta-rescaled series at an interior
point. -/
def thetaInteriorOrder
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (_hf : f ≠ 0)
    (z : UpperHalfPlane) : ℕ :=
  (analyticOrderAt (thetaComplexRescaledFun f) (z : ℂ)).toNat

/-- Casting `thetaInteriorOrder` back to `ℕ∞` recovers the analytic order. -/
theorem natCast_thetaInteriorOrder
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (_hf : f ≠ 0)
    (z : UpperHalfPlane) :
    (thetaInteriorOrder f _hf z : ℕ∞) =
      analyticOrderAt (thetaComplexRescaledFun f) (z : ℂ) := by
  exact ENat.natCast_toNat_eq_self.mpr
    (analyticOrderAt_thetaComplexRescaledFun_ne_top f _hf z)

/-- An interior analytic order is zero exactly when the rescaled series does not vanish. -/
theorem thetaInteriorOrder_eq_zero_iff
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (z : UpperHalfPlane) :
    thetaInteriorOrder f hf z = 0 ↔ thetaRescaledFun f z ≠ 0 := by
  rw [← Nat.cast_eq_zero (R := ℕ∞), natCast_thetaInteriorOrder]
  exact (analyticOnNhd_thetaComplexRescaledFun f (z : ℂ) z.im_pos).analyticOrderAt_eq_zero

/-- A zero of a nonzero rescaled series has analytic order at least one. -/
theorem one_le_thetaInteriorOrder_of_eq_zero
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (z : UpperHalfPlane) (hz : thetaRescaledFun f z = 0) :
    1 ≤ thetaInteriorOrder f hf z := by
  rw [Nat.one_le_iff_ne_zero]
  exact (thetaInteriorOrder_eq_zero_iff f hf z).not.mpr (not_ne_iff.mpr hz)

/-- The forced fixed-point zero for negative sign has genuine analytic order at least one. -/
theorem one_le_thetaInteriorOrder_I_of_negative
    {kappa theta : ℝ}
    (f : AutomorphicSeries kappa theta (-1 : ℂ)) (hf : f ≠ 0) :
    1 ≤ thetaInteriorOrder f hf UpperHalfPlane.I :=
  one_le_thetaInteriorOrder_of_eq_zero f hf UpperHalfPlane.I
    (thetaRescaledFun_I_eq_zero_of_negative f)

/-- The actual orbifold contribution at the order-two elliptic point, defined as one half of its
analytic zero order. -/
def thetaEllipticOrbifoldOrder
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) : ℝ :=
  thetaInteriorOrder f hf UpperHalfPlane.I / 2

/-- The genuine elliptic orbifold order is nonnegative. -/
theorem thetaEllipticOrbifoldOrder_nonneg
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) :
    0 ≤ thetaEllipticOrbifoldOrder f hf := by
  unfold thetaEllipticOrbifoldOrder
  positivity

/-- Negative Fricke sign forces an orbifold contribution of at least `1/2`. -/
theorem one_half_le_thetaEllipticOrbifoldOrder_of_negative
    {kappa theta : ℝ}
    (f : AutomorphicSeries kappa theta (-1 : ℂ)) (hf : f ≠ 0) :
    1 / 2 ≤ thetaEllipticOrbifoldOrder f hf := by
  unfold thetaEllipticOrbifoldOrder
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast one_le_thetaInteriorOrder_I_of_negative f hf)
    (by norm_num)

/-! ## Regular logarithmic Laplacian away from the divisor -/

/-- The logarithm of the rescaled holomorphic factor.  This is the singular part of the
logarithmic Petersson norm; its pointwise value at a zero is harmless because all differential
claims are made away from the zero set. -/
def thetaLogHolomorphicNorm
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (z : ℂ) : ℝ :=
  Real.log ‖thetaComplexRescaledFun f z‖

/-- Away from zeros, the logarithm of the holomorphic factor is harmonic. -/
theorem harmonicAt_thetaLogHolomorphicNorm
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet)
    (hfz : thetaComplexRescaledFun f z ≠ 0) :
    HarmonicAt (thetaLogHolomorphicNorm f) z := by
  unfold thetaLogHolomorphicNorm
  exact (analyticOnNhd_thetaComplexRescaledFun f z hz).harmonicAt_log_norm hfz

/-- Consequently, the classical Laplacian of the logarithmic holomorphic factor vanishes at
every nonzero point. -/
theorem laplacian_thetaLogHolomorphicNorm_eq_zero
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet)
    (hfz : thetaComplexRescaledFun f z ≠ 0) :
    Laplacian.laplacian (thetaLogHolomorphicNorm f) z = 0 := by
  exact (harmonicAt_thetaLogHolomorphicNorm f hz hfz).2.eq_of_nhds

/-- The Euclidean Laplacian of `log (Im Z)` on the upper half-plane. -/
theorem laplacian_log_im (z : ℂ) (hz : 0 < z.im) :
    Laplacian.laplacian (fun w : ℂ ↦ Real.log w.im) z = -(z.im ^ 2)⁻¹ := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  change
    iteratedFDeriv ℝ 2 (fun w : ℂ ↦ Real.log w.im) z ![1, 1] +
      iteratedFDeriv ℝ 2 (fun w : ℂ ↦ Real.log w.im) z ![Complex.I, Complex.I] = _
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  have hfirst : Filter.EventuallyEq (nhds z)
      (fderiv ℝ (fun w : ℂ ↦ Real.log w.im))
      (fun w ↦ (w.im)⁻¹ • Complex.imCLM) := by
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with w hw
    change fderiv ℝ (fun w : ℂ ↦ Real.log (Complex.imCLM w)) w = _
    rw [fderiv.log Complex.imCLM.differentiableAt (ne_of_gt hw)]
    simp
  rw [hfirst.fderiv_eq]
  have hinv : DifferentiableAt ℝ (fun w : ℂ ↦ w.im⁻¹) z :=
    Complex.imCLM.differentiableAt.inv (ne_of_gt hz)
  rw [fderiv_smul_const hinv Complex.imCLM]
  have hfdinv := (hasFDerivAt_inv (ne_of_gt hz)).comp z Complex.imCLM.hasFDerivAt
  have hfd : fderiv ℝ (fun w : ℂ ↦ w.im⁻¹) z =
      ContinuousLinearMap.toSpanSingleton ℝ (-(z.im ^ 2)⁻¹) ∘L Complex.imCLM := by
    change fderiv ℝ ((fun x : ℝ ↦ x⁻¹) ∘ Complex.imCLM) z = _
    exact hfdinv.fderiv
  rw [hfd]
  simp [ContinuousLinearMap.comp_apply, Complex.imCLM_apply, pow_two]

/-- Complex-plane expression for the logarithmic Petersson norm,
`(κ/2) log(Im Z) + log ‖H(Z)‖`. -/
def thetaLogPeterssonNormComplex
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (z : ℂ) : ℝ :=
  (kappa / 2) * Real.log z.im + thetaLogHolomorphicNorm f z

/-- At a nonzero value, the complex-plane expression is literally the logarithm of the Petersson
norm defined in `Appendix.Valence`. -/
theorem thetaLogPeterssonNormComplex_coe
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane)
    (hfz : thetaRescaledFun f z ≠ 0) :
    thetaLogPeterssonNormComplex f (z : ℂ) =
      Real.log (thetaPeterssonNorm f z) := by
  unfold thetaLogPeterssonNormComplex thetaLogHolomorphicNorm thetaPeterssonNorm
  rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos z.im_pos _))
      (norm_ne_zero_iff.mpr hfz),
    Real.log_rpow z.im_pos]
  rfl

/-- Away from the analytic divisor, the Euclidean logarithmic Laplacian is exactly the smooth
curvature term `-κ/(2 y²)`.  The missing distributional extension adds the point masses carried by
`thetaInteriorOrder`. -/
theorem laplacian_thetaLogPeterssonNormComplex
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet)
    (hfz : thetaComplexRescaledFun f z ≠ 0) :
    Laplacian.laplacian (thetaLogPeterssonNormComplex f) z =
      -(kappa / 2) * (z.im ^ 2)⁻¹ := by
  let logIm : ℂ → ℝ := fun w ↦ Real.log w.im
  have hlog : ContDiffAt ℝ 2 logIm z := by
    exact Complex.imCLM.contDiff.contDiffAt.log (ne_of_gt hz)
  have hhol := (harmonicAt_thetaLogHolomorphicNorm f hz hfz).1
  change Laplacian.laplacian
    ((fun w ↦ (kappa / 2) • logIm w) + thetaLogHolomorphicNorm f) z = _
  rw [(hlog.const_smul (kappa / 2)).laplacian_add hhol]
  have hsmul := InnerProductSpace.laplacian_smul (kappa / 2) hlog
  change Laplacian.laplacian (fun w ↦ (kappa / 2) • logIm w) z = _ at hsmul
  rw [hsmul,
    laplacian_log_im z hz,
    laplacian_thetaLogHolomorphicNorm_eq_zero f hz hfz]
  simp [smul_eq_mul]

/-- Hyperbolic normalization of the preceding regular logarithmic Laplacian. -/
theorem hyperbolicLaplacian_thetaLogPeterssonNormComplex
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet)
    (hfz : thetaComplexRescaledFun f z ≠ 0) :
    z.im ^ 2 * Laplacian.laplacian (thetaLogPeterssonNormComplex f) z =
      -(kappa / 2) := by
  rw [laplacian_thetaLogPeterssonNormComplex f hz hfz]
  have hzim : z.im ≠ 0 := (show 0 < z.im from hz).ne'
  calc
    z.im ^ 2 * (-(kappa / 2) * (z.im ^ 2)⁻¹) =
        -(kappa / 2) * (z.im ^ 2 * (z.im ^ 2)⁻¹) := by ring
    _ = -(kappa / 2) := by rw [mul_inv_cancel₀ (pow_ne_zero 2 hzim), mul_one]

/-- The logarithmic Petersson norm is invariant under the full generated theta subgroup wherever
the Fricke sign is unitary. -/
theorem thetaLogPeterssonNorm_ThetaGroup
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hepsilon : ‖epsilon‖ = 1)
    (gamma : SL(2, ℤ)) (hgamma : gamma ∈ ThetaGroup) (z : UpperHalfPlane) :
    Real.log (thetaPeterssonNorm f (gamma • z)) =
      Real.log (thetaPeterssonNorm f z) := by
  rw [thetaPeterssonNorm_ThetaGroup f hepsilon gamma hgamma z]

/-! ## Jensen formula and the exact puncture contribution -/

/-- Jensen's formula for the rescaled automorphic series on every closed disk contained in the
upper half-plane.  This is an unconditional local Green formula: the divisor terms are the actual
analytic zero orders, not supplied data. -/
theorem thetaJensenFormula
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon)
    {c : ℂ} {R : ℝ} (hR : R ≠ 0)
    (hball : Metric.closedBall c |R| ⊆ UpperHalfPlane.upperHalfPlaneSet) :
    Real.circleAverage (thetaLogHolomorphicNorm f) c R =
      ∑ᶠ u, MeromorphicOn.divisor (thetaComplexRescaledFun f)
          (Metric.closedBall c |R|) u * Real.log (R * ‖c - u‖⁻¹) +
        MeromorphicOn.divisor (thetaComplexRescaledFun f)
          (Metric.closedBall c |R|) c * Real.log R +
        Real.log ‖meromorphicTrailingCoeffAt (thetaComplexRescaledFun f) c‖ := by
  unfold thetaLogHolomorphicNorm
  exact ((analyticOnNhd_thetaComplexRescaledFun f).mono hball).meromorphicOn
    |>.circleAverage_log_norm hR

/-- The divisor in the local Jensen formula is nonnegative because the rescaled series is
holomorphic. -/
theorem thetaDivisor_nonneg_on_closedBall
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon)
    {c : ℂ} {R : ℝ}
    (hball : Metric.closedBall c |R| ⊆ UpperHalfPlane.upperHalfPlaneSet) :
    0 ≤ MeromorphicOn.divisor (thetaComplexRescaledFun f)
      (Metric.closedBall c |R|) :=
  MeromorphicOn.AnalyticOnNhd.divisor_nonneg
    ((analyticOnNhd_thetaComplexRescaledFun f).mono hball)

/-- On a disk contained in the upper half-plane, the divisor at its center is the genuine
natural-valued interior order. -/
theorem thetaDivisor_center_eq_interiorOrder
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (z : UpperHalfPlane) {R : ℝ}
    (hball : Metric.closedBall (z : ℂ) |R| ⊆
      UpperHalfPlane.upperHalfPlaneSet) :
    MeromorphicOn.divisor (thetaComplexRescaledFun f)
        (Metric.closedBall (z : ℂ) |R|) (z : ℂ) =
      thetaInteriorOrder f hf z := by
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply
    ((analyticOnNhd_thetaComplexRescaledFun f).mono hball) (by simp)]
  rw [← natCast_thetaInteriorOrder f hf z]
  simp

/-- The zero divisor has finite support on every compact subset of the upper half-plane.  This is
the finiteness input needed to delete finitely many small disks before applying a global Green
formula. -/
theorem finiteSupport_thetaDivisor_on_compact
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) {K : Set ℂ}
    (hK : IsCompact K) :
    (MeromorphicOn.divisor (thetaComplexRescaledFun f) K).support.Finite :=
  (MeromorphicOn.divisor (thetaComplexRescaledFun f) K).finiteSupport hK

/-- A nonzero rescaled series has only finitely many zeros on a compact subset of the upper
half-plane. -/
theorem finite_zeroSet_on_compact
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ UpperHalfPlane.upperHalfPlaneSet) :
    {z | z ∈ K ∧ thetaComplexRescaledFun f z = 0}.Finite := by
  apply (finiteSupport_thetaDivisor_on_compact f hK).subset
  intro z hz
  rw [Function.mem_support]
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply
    ((analyticOnNhd_thetaComplexRescaledFun f).mono hKU) hz.1]
  have horder0 : analyticOrderAt (thetaComplexRescaledFun f) z ≠ 0 :=
    (analyticOnNhd_thetaComplexRescaledFun f z (hKU hz.1)).analyticOrderAt_ne_zero.mpr hz.2
  have hordTop : analyticOrderAt (thetaComplexRescaledFun f) z ≠ ⊤ := by
    let uz : UpperHalfPlane := ⟨z, hKU hz.1⟩
    exact analyticOrderAt_thetaComplexRescaledFun_ne_top f hf uz
  simp [WithTop.untop₀_eq_zero, horder0, hordTop]

/-! ## Concrete target for the unavailable global Green theorem -/

/-- The open truncated theta region, before deleting small disks around its interior zeros.
It is the portion of `|re Z| < 1`, `1 < ‖Z‖` between the horizontal heights `Y₀` and `Y₁`. -/
def truncatedThetaDomain (Y₀ Y₁ : ℝ) : Set ℂ :=
  {z | |z.re| < 1 ∧ 1 < ‖z‖ ∧ Y₀ < z.im ∧ z.im < Y₁}

/-- The strict theta truncation is open in the complex plane. -/
theorem isOpen_truncatedThetaDomain (Y₀ Y₁ : ℝ) :
    IsOpen (truncatedThetaDomain Y₀ Y₁) := by
  unfold truncatedThetaDomain
  simpa only [Set.ofPred_and] using
    (isOpen_lt Complex.continuous_re.abs continuous_const).inter
      ((isOpen_lt continuous_const continuous_norm).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))

/-- A nonnegative lower cutoff places the strict truncation in the upper half-plane. -/
theorem truncatedThetaDomain_subset_upperHalfPlaneSet
    {Y₀ Y₁ : ℝ} (hY₀ : 0 ≤ Y₀) :
    truncatedThetaDomain Y₀ Y₁ ⊆ UpperHalfPlane.upperHalfPlaneSet := by
  intro z hz
  exact hY₀.trans_lt hz.2.2.1

/-- Closed truncation used to obtain a compact zero set before puncturing. -/
def closedTruncatedThetaDomain (Y₀ Y₁ : ℝ) : Set ℂ :=
  {z | |z.re| ≤ 1 ∧ 1 ≤ ‖z‖ ∧ Y₀ ≤ z.im ∧ z.im ≤ Y₁}

/-- The weak-inequality theta truncation is closed. -/
theorem isClosed_closedTruncatedThetaDomain (Y₀ Y₁ : ℝ) :
    IsClosed (closedTruncatedThetaDomain Y₀ Y₁) := by
  unfold closedTruncatedThetaDomain
  simpa only [Set.ofPred_and] using
    (isClosed_le Complex.continuous_re.abs continuous_const).inter
      ((isClosed_le continuous_const continuous_norm).inter
        ((isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_le Complex.continuous_im continuous_const)))

/-- A closed theta truncation with nonnegative lower height is bounded. -/
theorem isBounded_closedTruncatedThetaDomain
    {Y₀ Y₁ : ℝ} (hY₀ : 0 ≤ Y₀) :
    Bornology.IsBounded (closedTruncatedThetaDomain Y₀ Y₁) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨1 + |Y₁|, ?_⟩
  intro z hz
  have himnonneg : 0 ≤ z.im := hY₀.trans hz.2.2.1
  calc
    ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ = |z.re| + z.im := by rw [abs_of_nonneg himnonneg]
    _ ≤ 1 + Y₁ := add_le_add hz.1 hz.2.2.2
    _ ≤ 1 + |Y₁| := add_le_add_right (le_abs_self Y₁) 1

/-- A closed theta truncation with nonnegative lower height is compact. -/
theorem isCompact_closedTruncatedThetaDomain
    {Y₀ Y₁ : ℝ} (hY₀ : 0 ≤ Y₀) :
    IsCompact (closedTruncatedThetaDomain Y₀ Y₁) :=
  Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_closedTruncatedThetaDomain Y₀ Y₁,
      isBounded_closedTruncatedThetaDomain hY₀⟩

/-- A positive lower cutoff places the closed truncation in the upper half-plane. -/
theorem closedTruncatedThetaDomain_subset_upperHalfPlaneSet
    {Y₀ Y₁ : ℝ} (hY₀ : 0 < Y₀) :
    closedTruncatedThetaDomain Y₀ Y₁ ⊆
      UpperHalfPlane.upperHalfPlaneSet := by
  intro z hz
  exact hY₀.trans_le hz.2.2.1

/-- There are finitely many punctures in every positive-height compact theta truncation. -/
theorem finite_zeroSet_closedTruncatedThetaDomain
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    {Y₀ Y₁ : ℝ} (hY₀ : 0 < Y₀) :
    {z | z ∈ closedTruncatedThetaDomain Y₀ Y₁ ∧
      thetaComplexRescaledFun f z = 0}.Finite :=
  finite_zeroSet_on_compact f hf
    (isCompact_closedTruncatedThetaDomain hY₀.le)
    (closedTruncatedThetaDomain_subset_upperHalfPlaneSet hY₀)

end

end MeyerProblem.Appendix
