import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Group.Measure
import MeyerProblem.Appendix.GreenValence

/-!
# Distributional logarithmic Laplacians for the theta series

This file constructs the honest test-function distributions induced by the locally integrable
functions `log ‖H‖` and `(kappa / 2) log (im z) + log ‖H‖` on the upper half-plane.  It also
constructs the smooth curvature distribution and the finite sums of genuine Dirac masses whose
coefficients are the analytic orders already proved in `Appendix.GreenValence`.

The pinned Mathlib distribution API has derivatives and Dirac deltas, but it does not yet contain
the fundamental-solution identity

`Delta (log ‖z - c‖) = 2 * pi * delta_c`

for compactly supported smooth tests.  Consequently this module does not claim the full
Poincare--Lelong equality.  Instead, it proves all of the surrounding statements without an
assumption: local integrability, the exact compact-test actions, the genuine local logarithmic
factorization, and the finite point-mass action.  The one remaining equality is thereby reduced
to the general logarithmic fundamental-solution/Green identity rather than hidden in a
certificate.
-/

namespace MeyerProblem.Appendix

noncomputable section

open Complex Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENat Manifold MatrixGroups UpperHalfPlane

/-! ## Local integrability of the planar logarithmic kernel -/

/-- The planar logarithmic kernel is locally Lebesgue integrable. -/
theorem locallyIntegrable_log_norm_complex :
    LocallyIntegrable (fun z : ℂ ↦ Real.log ‖z‖) volume := by
  intro z
  by_cases hz : z = 0
  · subst z
    refine ⟨ball 0 1, ball_mem_nhds 0 zero_lt_one, ?_⟩
    apply integrableOn_ball_of_norm_le_rpow (E := ℂ) (F := ℝ)
      (by norm_num : 1 ≤ Module.finrank ℝ ℂ) (C := 1) (α := 1)
      (by norm_num : (1 : ℝ) < Module.finrank ℝ ℂ)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
      by_cases hw0 : w = 0
      · simp [hw0]
      · have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        have hwnorm_one : ‖w‖ ≤ 1 := by
          have : ‖w‖ < 1 := by simpa [mem_ball, dist_zero_right] using hw
          exact this.le
        have hlog := Real.abs_log_mul_self_lt ‖w‖ hwnorm hwnorm_one
        rw [abs_mul, abs_of_nonneg (norm_nonneg w)] at hlog
        rw [Real.norm_eq_abs, one_mul, Real.rpow_neg_one]
        rw [← one_div]
        exact (le_div_iff₀ hwnorm).2 (by simpa [div_eq_mul_inv] using hlog.le)
    · exact (Real.measurable_log.comp continuous_norm.measurable).aestronglyMeasurable
  · have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let r : ℝ := ‖z‖ / 2
    have hr : 0 < r := by dsimp [r]; positivity
    have hne : ∀ w ∈ closedBall z r, w ≠ 0 := by
      intro w hw hw0
      subst w
      have hdist : ‖z‖ ≤ r := by
        simpa [mem_closedBall, dist_zero_left] using hw
      dsimp [r] at hdist
      linarith
    have hcont : ContinuousOn (fun w : ℂ ↦ Real.log ‖w‖) (closedBall z r) := by
      intro w hw
      exact (Real.continuousAt_log (norm_ne_zero_iff.mpr (hne w hw))).comp_continuousWithinAt
        continuous_norm.continuousAt.continuousWithinAt
    refine ⟨closedBall z r, closedBall_mem_nhds z hr, ?_⟩
    exact hcont.integrableOn_compact (isCompact_closedBall z r)

/-- Translation of the planar logarithmic kernel is locally integrable. -/
theorem locallyIntegrable_log_norm_sub_complex (c : ℂ) :
    LocallyIntegrable (fun z : ℂ ↦ Real.log ‖z - c‖) volume := by
  let e : ℂ ≃ₜ ℂ := Homeomorph.addRight (-c)
  have hmap : Measure.map e volume = volume :=
    (measurePreserving_add_right volume (-c)).map_eq
  have h := (locallyIntegrable_map_homeomorph e
    (f := fun z : ℂ ↦ Real.log ‖z‖) (μ := volume)).mp
    (hmap.symm ▸ locallyIntegrable_log_norm_complex)
  simpa [e, Function.comp_def, sub_eq_add_neg] using h

/-! ## A general locally integrable holomorphic logarithm -/

/-- A holomorphic function with finite analytic order has a locally integrable logarithmic norm.
The proof uses the actual analytic factorization at each point and the locally integrable planar
kernel; no zero divisor is supplied as data. -/
theorem locallyIntegrableOn_log_norm_of_analyticOnNhd
    {U : Set ℂ} {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F U)
    (hfinite : ∀ z ∈ U, analyticOrderAt F z ≠ ⊤) :
    LocallyIntegrableOn (fun z ↦ Real.log ‖F z‖) U volume := by
  intro c hc
  let m : ℕ := (analyticOrderAt F c).toNat
  have horder : analyticOrderAt F c = (m : ℕ∞) := by
    symm
    exact ENat.natCast_toNat_eq_self.mpr (hfinite c hc)
  obtain ⟨g, hg, hgc, hfactor⟩ :=
    ((hF c hc).analyticOrderAt_eq_natCast).mp horder
  have hgood : ∀ᶠ z in nhds c,
      AnalyticAt ℂ g z ∧ g z ≠ 0 ∧ F z = (z - c) ^ m * g z := by
    filter_upwards [hg.eventually_analyticAt,
      hg.continuousAt.eventually_ne hgc, hfactor] with z hga hgne hfac
    simpa only [smul_eq_mul] using ⟨hga, hgne, hfac⟩
  rcases (Metric.mem_nhds_iff.mp hgood) with ⟨rho, hrho, hgood_rho⟩
  let r : ℝ := rho / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrho' : r < rho := by dsimp [r]; linarith
  have hclosed : closedBall c r ⊆ ball c rho := closedBall_subset_ball hrho'
  have hreg_cont : ContinuousOn (fun z : ℂ ↦ Real.log ‖g z‖) (closedBall c r) := by
    intro z hz
    have hgz := hgood_rho (hclosed hz)
    exact (((Real.continuousAt_log (norm_ne_zero_iff.mpr hgz.2.1)).comp
      continuous_norm.continuousAt).comp hgz.1.continuousAt).continuousWithinAt
  have hreg : IntegrableOn (fun z : ℂ ↦ Real.log ‖g z‖) (closedBall c r) volume :=
    hreg_cont.integrableOn_compact (isCompact_closedBall c r)
  have hsing0 : IntegrableOn (fun z : ℂ ↦ Real.log ‖z - c‖)
      (closedBall c r) volume :=
    (locallyIntegrable_log_norm_sub_complex c).integrableOn_isCompact
      (isCompact_closedBall c r)
  have hsing : IntegrableOn
      (fun z : ℂ ↦ (m : ℝ) * Real.log ‖z - c‖) (closedBall c r) volume := by
    change Integrable ((m : ℝ) • (fun z : ℂ ↦ Real.log ‖z - c‖))
      (volume.restrict (closedBall c r))
    exact hsing0.smul (m : ℝ)
  have hsum : IntegrableOn
      (fun z : ℂ ↦ (m : ℝ) * Real.log ‖z - c‖ + Real.log ‖g z‖)
      (closedBall c r) volume := by
    exact hsing.add hreg
  refine ⟨closedBall c r, nhdsWithin_le_nhds (closedBall_mem_nhds c hr), ?_⟩
  apply hsum.congr
  filter_upwards [ae_restrict_mem measurableSet_closedBall,
    ae_restrict_of_ae (volume.ae_ne c)] with z hz hzc
  have hgz := hgood_rho (hclosed hz)
  rw [hgz.2.2, norm_mul, norm_pow,
    Real.log_mul (pow_ne_zero m (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzc)))
      (norm_ne_zero_iff.mpr hgz.2.1),
    Real.log_pow]

/-- The logarithmic norm of the theta-rescaled holomorphic series is locally integrable on the
upper half-plane. -/
theorem locallyIntegrableOn_thetaLogHolomorphicNorm
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) :
    LocallyIntegrableOn (thetaLogHolomorphicNorm f)
      UpperHalfPlane.upperHalfPlaneSet volume := by
  apply locallyIntegrableOn_log_norm_of_analyticOnNhd
    (analyticOnNhd_thetaComplexRescaledFun f)
  intro z hz
  let uz : UpperHalfPlane := ⟨z, hz⟩
  exact analyticOrderAt_thetaComplexRescaledFun_ne_top f hf uz

/-! ## Honest compact-test distributions -/

/-- The upper half-plane as the open set on which the distributions in this file live. -/
def thetaUpperHalfPlaneOpens : Opens ℂ :=
  ⟨UpperHalfPlane.upperHalfPlaneSet, UpperHalfPlane.isOpen_upperHalfPlaneSet⟩

/-- A smooth compactly supported real test function on the upper half-plane. -/
abbrev ThetaTestFunction := TestFunction thetaUpperHalfPlaneOpens ℝ ⊤

/-- A real locally integrable function on an open set defines a distribution by integration
against compactly supported smooth tests. -/
def locallyIntegrableDistribution {Omega : Opens ℂ} (u : ℂ → ℝ) :
    Distribution Omega ℝ ⊤ :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℝ ℝ) volume u

/-- Evaluation of a distribution induced by a locally integrable function. -/
theorem locallyIntegrableDistribution_apply
    {Omega : Opens ℂ} {u : ℂ → ℝ}
    (hu : LocallyIntegrableOn u Omega volume) (phi : TestFunction Omega ℝ ⊤) :
    locallyIntegrableDistribution u phi = ∫ z, phi z * u z := by
  exact TestFunction.integralAgainstBilinCLM_eq_integral hu

/-- The distribution induced by the logarithmic norm of the theta-rescaled series. -/
def thetaLogHolomorphicDistribution
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) :
    Distribution thetaUpperHalfPlaneOpens ℝ ⊤ :=
  locallyIntegrableDistribution (thetaLogHolomorphicNorm f)

/-- Exact compact-test action of `thetaLogHolomorphicDistribution`. -/
theorem thetaLogHolomorphicDistribution_apply
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (phi : ThetaTestFunction) :
    thetaLogHolomorphicDistribution f phi =
      ∫ z, phi z * thetaLogHolomorphicNorm f z := by
  exact locallyIntegrableDistribution_apply
    (locallyIntegrableOn_thetaLogHolomorphicNorm f hf) phi

/-! ## The logarithmic Petersson distribution -/

/-- The smooth function `log (im z)` is locally integrable on the upper half-plane. -/
theorem locallyIntegrableOn_log_im_upperHalfPlane :
    LocallyIntegrableOn (fun z : ℂ ↦ Real.log z.im)
      UpperHalfPlane.upperHalfPlaneSet volume := by
  apply ContinuousOn.locallyIntegrableOn
  · intro z hz
    exact ((Real.continuousAt_log (ne_of_gt hz)).comp
      Complex.continuous_im.continuousAt).continuousWithinAt
  · exact UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet

/-- The logarithmic Petersson norm is locally integrable, including at every interior zero of
the holomorphic factor. -/
theorem locallyIntegrableOn_thetaLogPeterssonNormComplex
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) :
    LocallyIntegrableOn (thetaLogPeterssonNormComplex f)
      UpperHalfPlane.upperHalfPlaneSet volume := by
  have hsmooth := locallyIntegrableOn_log_im_upperHalfPlane.smul (kappa / 2)
  have hsing := locallyIntegrableOn_thetaLogHolomorphicNorm f hf
  change LocallyIntegrableOn
    ((kappa / 2) • (fun z : ℂ ↦ Real.log z.im) + thetaLogHolomorphicNorm f)
      UpperHalfPlane.upperHalfPlaneSet volume
  exact hsmooth.add hsing

/-- The distribution induced by the full logarithmic Petersson norm. -/
def thetaLogPeterssonDistribution
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) :
    Distribution thetaUpperHalfPlaneOpens ℝ ⊤ :=
  locallyIntegrableDistribution (thetaLogPeterssonNormComplex f)

/-- Exact compact-test action of the logarithmic Petersson distribution. -/
theorem thetaLogPeterssonDistribution_apply
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (phi : ThetaTestFunction) :
    thetaLogPeterssonDistribution f phi =
      ∫ z, phi z * thetaLogPeterssonNormComplex f z := by
  exact locallyIntegrableDistribution_apply
    (locallyIntegrableOn_thetaLogPeterssonNormComplex f hf) phi

/-! ## Distributional Laplacian and its exact test action -/

/-- The Laplacian on upper-half-plane distributions, constructed from the two real directional
derivatives in the standard orthonormal basis of the complex plane. -/
def thetaDistributionLaplacian :
    Distribution thetaUpperHalfPlaneOpens ℝ ⊤ →L[ℝ]
      Distribution thetaUpperHalfPlaneOpens ℝ ⊤ :=
  LineDeriv.laplacianCLM ℝ ℂ (Distribution thetaUpperHalfPlaneOpens ℝ ⊤)

/-- The matching Laplacian on smooth compactly supported tests. -/
def thetaTestLaplacian : ThetaTestFunction →L[ℝ] ThetaTestFunction :=
  LineDeriv.laplacianCLM ℝ ℂ ThetaTestFunction

/-- Distributional differentiation twice has positive sign: the distributional Laplacian acts
by applying the classical test-function Laplacian. -/
theorem thetaDistributionLaplacian_apply
    (T : Distribution thetaUpperHalfPlaneOpens ℝ ⊤) (phi : ThetaTestFunction) :
    thetaDistributionLaplacian T phi = T (thetaTestLaplacian phi) := by
  rw [thetaDistributionLaplacian, thetaTestLaplacian,
    LineDeriv.laplacianCLM_eq_sum (stdOrthonormalBasis ℝ ℂ),
    LineDeriv.laplacianCLM_eq_sum (stdOrthonormalBasis ℝ ℂ)]
  rw [sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Distribution.lineDerivOp_apply_apply, Distribution.lineDerivOp_apply_apply]
  simp

/-- The distributional logarithmic Laplacian has the expected honest weak action
`phi ↦ integral log‖H‖ * Delta phi`. -/
theorem thetaDistributionLaplacian_logHolomorphic_apply
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (phi : ThetaTestFunction) :
    thetaDistributionLaplacian (thetaLogHolomorphicDistribution f) phi =
      ∫ z, thetaTestLaplacian phi z * thetaLogHolomorphicNorm f z := by
  rw [thetaDistributionLaplacian_apply,
    thetaLogHolomorphicDistribution_apply f hf]

/-- The weak Laplacian of the full Petersson logarithm acts by
`phi ↦ integral logPetersson * Delta phi`. -/
theorem thetaDistributionLaplacian_logPetersson_apply
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (phi : ThetaTestFunction) :
    thetaDistributionLaplacian (thetaLogPeterssonDistribution f) phi =
      ∫ z, thetaTestLaplacian phi z * thetaLogPeterssonNormComplex f z := by
  rw [thetaDistributionLaplacian_apply,
    thetaLogPeterssonDistribution_apply f hf]

/-! ## Genuine local logarithmic coefficient -/

/-- Near any interior point, away from the center itself, the logarithmic singularity has
coefficient exactly equal to the genuine analytic order `thetaInteriorOrder`; the remainder is
the logarithm of a nonvanishing analytic function. -/
theorem exists_eventuallyEq_thetaLogHolomorphicNorm_factorization
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (z : UpperHalfPlane) :
    ∃ g : ℂ → ℂ,
      AnalyticAt ℂ g (z : ℂ) ∧ g z ≠ 0 ∧
      ∀ᶠ w in nhdsWithin (z : ℂ) ({(z : ℂ)} : Set ℂ)ᶜ,
        thetaLogHolomorphicNorm f w =
          (thetaInteriorOrder f hf z : ℝ) * Real.log ‖w - (z : ℂ)‖ +
            Real.log ‖g w‖ := by
  have horder := (natCast_thetaInteriorOrder f hf z).symm
  obtain ⟨g, hg, hgz, hfactor⟩ :=
    ((analyticOnNhd_thetaComplexRescaledFun f (z : ℂ) z.im_pos).analyticOrderAt_eq_natCast).mp
      horder
  refine ⟨g, hg, hgz, ?_⟩
  filter_upwards [hfactor.filter_mono inf_le_left,
    hg.continuousAt.eventually_ne hgz |>.filter_mono inf_le_left,
    self_mem_nhdsWithin] with w hfac hgw hwz
  have hwne : w - (z : ℂ) ≠ 0 := sub_ne_zero.mpr hwz
  simp only [thetaLogHolomorphicNorm, smul_eq_mul] at hfac ⊢
  rw [hfac, norm_mul, norm_pow,
    Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr hwne))
      (norm_ne_zero_iff.mpr hgw),
    Real.log_pow]

/-! ## The Petersson logarithm, curvature, and finite point masses -/

/-- The smooth curvature density in the Euclidean Poincare--Lelong normalization. -/
def thetaPeterssonCurvatureDensity (kappa : ℝ) (z : ℂ) : ℝ :=
  -(kappa / 2) * (z.im ^ 2)⁻¹

/-- The curvature density is locally integrable on the upper half-plane. -/
theorem locallyIntegrableOn_thetaPeterssonCurvatureDensity (kappa : ℝ) :
    LocallyIntegrableOn (thetaPeterssonCurvatureDensity kappa)
      UpperHalfPlane.upperHalfPlaneSet volume := by
  apply ContinuousOn.locallyIntegrableOn
  · intro z hz
    unfold thetaPeterssonCurvatureDensity
    exact (continuousAt_const.mul
      ((Complex.continuous_im.continuousAt.pow 2).inv₀
        (pow_ne_zero 2 (ne_of_gt hz)))).continuousWithinAt
  · exact UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet

/-- The smooth curvature term as an honest distribution. -/
def thetaPeterssonCurvatureDistribution (kappa : ℝ) :
    Distribution thetaUpperHalfPlaneOpens ℝ ⊤ :=
  locallyIntegrableDistribution (thetaPeterssonCurvatureDensity kappa)

theorem thetaPeterssonCurvatureDistribution_apply (kappa : ℝ)
    (phi : ThetaTestFunction) :
    thetaPeterssonCurvatureDistribution kappa phi =
      ∫ z, phi z * thetaPeterssonCurvatureDensity kappa z := by
  exact locallyIntegrableDistribution_apply
    (locallyIntegrableOn_thetaPeterssonCurvatureDensity kappa) phi

/-- A finite sum of the actual theta zero orders as `2*pi`-normalized Dirac masses. -/
def thetaFinitePoincareLelongMass
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (P : Finset UpperHalfPlane) :
    Distribution thetaUpperHalfPlaneOpens ℝ ⊤ :=
  ∑ z ∈ P, (2 * Real.pi * thetaInteriorOrder f hf z : ℝ) •
    Distribution.delta (z : ℂ)

/-- Exact test action of the finite Poincare--Lelong point-mass distribution. -/
theorem thetaFinitePoincareLelongMass_apply
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (P : Finset UpperHalfPlane) (phi : ThetaTestFunction) :
    thetaFinitePoincareLelongMass f hf P phi =
      2 * Real.pi * ∑ z ∈ P, (thetaInteriorOrder f hf z : ℝ) * phi (z : ℂ) := by
  rw [thetaFinitePoincareLelongMass, sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  simp
  ring

/-- The finite point masses plus the smooth Petersson curvature form the exact right-hand-side
distribution expected on a compact region containing precisely the punctures in `P`.  This
definition does not assert that it equals the distributional Laplacian; that last equality is the
missing general logarithmic fundamental-solution/Green theorem described in the module header. -/
def thetaFinitePeterssonLaplacianRHS
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (P : Finset UpperHalfPlane) :
    Distribution thetaUpperHalfPlaneOpens ℝ ⊤ :=
  thetaFinitePoincareLelongMass f hf P + thetaPeterssonCurvatureDistribution kappa

/-- Exact compact-test action of the finite Poincare--Lelong plus curvature distribution. -/
theorem thetaFinitePeterssonLaplacianRHS_apply
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (P : Finset UpperHalfPlane) (phi : ThetaTestFunction) :
    thetaFinitePeterssonLaplacianRHS f hf P phi =
      2 * Real.pi * ∑ z ∈ P, (thetaInteriorOrder f hf z : ℝ) * phi (z : ℂ) +
        ∫ z, phi z * thetaPeterssonCurvatureDensity kappa z := by
  rw [thetaFinitePeterssonLaplacianRHS, add_apply,
    thetaFinitePoincareLelongMass_apply,
    thetaPeterssonCurvatureDistribution_apply]

end

end MeyerProblem.Appendix
