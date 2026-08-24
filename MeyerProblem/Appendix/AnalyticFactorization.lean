import MeyerProblem.Appendix.RectangleArgumentPrinciple
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.Analysis.Meromorphic.LogDeriv
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# Finite analytic factorization on a closed ball

This module extracts the finite zero divisor of a holomorphic function on a compact ball and
turns it into an exact logarithmic-derivative decomposition.  It is the local analytic input for
the theta-domain argument principle.
-/

namespace MeyerProblem.Appendix

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Interval

theorem finite_sdiff_of_mem_codiscreteWithin_isCompact
    {U s : Set ℂ} (hU : IsCompact U) (hs : s ∈ codiscreteWithin U) :
    (U \ s).Finite := by
  rw [codiscreteWithin_iff_locallyFiniteComplementWithin] at hs
  choose t ht hfin using fun z : U ↦ hs z z.property
  let o : U → Set ℂ := fun z ↦ interior (t z)
  have ho : ∀ z, IsOpen (o z) := fun z ↦ isOpen_interior
  have hzo : ∀ z : U, (z : ℂ) ∈ o z := fun z ↦ mem_interior_iff_mem_nhds.mpr (ht z)
  have hUo : U ⊆ ⋃ z, o z := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hzo ⟨z, hz⟩⟩
  obtain ⟨Z, hcover⟩ := hU.elim_finite_subcover o ho hUo
  have hfiniteUnion : (⋃ z ∈ Z, o z ∩ (U \ s)).Finite :=
    Z.finite_toSet.biUnion fun z hz ↦
      (hfin z).subset (fun x hx ↦ ⟨interior_subset hx.1, hx.2⟩)
  apply hfiniteUnion.subset
  intro x hx
  obtain ⟨z, hzZ, hxz⟩ := Set.mem_iUnion₂.mp (hcover hx.1)
  exact Set.mem_iUnion_of_mem z (Set.mem_iUnion_of_mem hzZ ⟨hxz, hx⟩)

theorem extract_zeros_poles_eqOn_ball
    {F : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hF : AnalyticOnNhd ℂ F (closedBall c R))
    (hfinite : ∀ z ∈ closedBall c R, analyticOrderAt F z ≠ ⊤) :
    ∃ g : ℂ → ℂ,
      AnalyticOnNhd ℂ g (closedBall c R) ∧
      (∀ z ∈ closedBall c R, g z ≠ 0) ∧
      ∀ z ∈ ball c R,
        F z = (∏ᶠ u, (z - u) ^
          (MeromorphicOn.divisor F (closedBall c R)) u) * g z := by
  let U : Set ℂ := closedBall c R
  let D := MeromorphicOn.divisor F U
  have hmer : MeromorphicOn F U := hF.meromorphicOn
  have hDfin : D.support.Finite := D.finiteSupport (isCompact_closedBall c R)
  have horder : ∀ u : U, meromorphicOrderAt F u ≠ ⊤ := by
    intro u
    rw [(hF u u.property).meromorphicOrderAt_eq]
    simp [hfinite u u.property]
  obtain ⟨g, hg, hgne, hfac⟩ := hmer.extract_zeros_poles horder hDfin
  refine ⟨g, hg, fun z hz ↦ hgne ⟨z, hz⟩, ?_⟩
  let P : ℂ → ℂ := ∏ᶠ u, (fun w : ℂ ↦ w - u) ^ D u
  have hPanalytic : ∀ z ∈ U, AnalyticAt ℂ P z := by
    intro z hz
    exact Function.FactorizedRational.analyticAt
      (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hF z)
  have hfac' : F =ᶠ[codiscreteWithin U] P * g := by
    simpa only [P, D, smul_eq_mul] using hfac
  have hgood : {z | F z = P z * g z} ∈ codiscreteWithin U := hfac'
  intro z hz
  have hzU : z ∈ U := ball_subset_closedBall hz
  have hpunctUnion : {w | F w = P w * g w} ∪ Uᶜ ∈ nhdsWithin z {z}ᶜ :=
    (mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hgood) z hzU
  have hUnhds : U ∈ nhds z := closedBall_mem_nhds_of_mem hz
  have hUnhdsNE : U ∈ nhdsWithin z {z}ᶜ :=
    mem_nhdsWithin_of_mem_nhds hUnhds
  have hpunct : F =ᶠ[nhdsWithin z {z}ᶜ] fun w ↦ P w * g w := by
    filter_upwards [hpunctUnion, hUnhdsNE] with w hw hwU
    exact hw.resolve_right (by simpa using hwU)
  have hFc : ContinuousAt F z := (hF z hzU).continuousAt
  have hPc : ContinuousAt P z := (hPanalytic z hzU).continuousAt
  have hgc : ContinuousAt g z := (hg z hzU).continuousAt
  have hvalue := tendsto_nhds_unique_of_eventuallyEq
    hFc.continuousWithinAt (hPc.mul hgc).continuousWithinAt hpunct
  exact hvalue.trans (by
    rw [Pi.mul_apply]
    congr 1
    change P z = ∏ᶠ u, (z - u) ^ D u
    change (∏ᶠ u, (fun w : ℂ ↦ w - u) ^ D u) z =
      ∏ᶠ u, (z - u) ^ D u
    rw [Function.FactorizedRational.finprod_eq_fun hDfin])

theorem exists_logDeriv_divisor_decomposition_on_ball
    {F : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hF : AnalyticOnNhd ℂ F (closedBall c R))
    (hfinite : ∀ z ∈ closedBall c R, analyticOrderAt F z ≠ ⊤) :
    ∃ g : ℂ → ℂ,
      AnalyticOnNhd ℂ g (closedBall c R) ∧
      (∀ z ∈ closedBall c R, g z ≠ 0) ∧
      ∀ z ∈ ball c R, F z ≠ 0 →
        logDeriv F z =
          ∑ᶠ u, ((MeromorphicOn.divisor F (closedBall c R)) u : ℂ) *
            (z - u)⁻¹ + logDeriv g z := by
  obtain ⟨g, hg, hgne, hfactor⟩ := extract_zeros_poles_eqOn_ball hF hfinite
  refine ⟨g, hg, hgne, ?_⟩
  let U : Set ℂ := closedBall c R
  let D := MeromorphicOn.divisor F U
  have hDfin : D.support.Finite := D.finiteSupport (isCompact_closedBall c R)
  let S := hDfin.toFinset
  intro z hz hFz
  have hfactor_nhds : F =ᶠ[nhds z]
      fun w ↦ (∏ᶠ u, (w - u) ^ D u) * g w := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    simpa only [U, D] using hfactor w hw
  have hfinprod : (fun w : ℂ ↦ ∏ᶠ u, (w - u) ^ D u) =
      fun w ↦ ∏ u ∈ S, (w - u) ^ D u := by
    funext w
    rw [finprod_eq_prod_of_mulSupport_subset (s := S)]
    intro u hu
    have hDu : D u ≠ 0 := by
      intro hzero
      simp [hzero] at hu
    simpa [S] using hDu
  have hPfun : (∏ᶠ u, (fun w : ℂ ↦ w - u) ^ D u) =
      fun w ↦ ∏ᶠ u, (w - u) ^ D u :=
    Function.FactorizedRational.finprod_eq_fun hDfin
  have hfacz : (∏ᶠ u, (z - u) ^ D u) * g z ≠ 0 := by
    simpa only [hfactor_nhds.self_of_nhds] using hFz
  have hprodne : (∏ u ∈ S, (z - u) ^ D u) ≠ 0 := by
    change (fun w ↦ ∏ u ∈ S, (w - u) ^ D u) z ≠ 0
    rw [← hfinprod]
    exact (mul_ne_zero_iff.mp hfacz).1
  have hgne_z : g z ≠ 0 := hgne z (ball_subset_closedBall hz)
  have hPdiff : DifferentiableAt ℂ
      (fun w : ℂ ↦ ∏ᶠ u, (w - u) ^ D u) z :=
    hPfun ▸ (Function.FactorizedRational.analyticAt
      (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hF z)).differentiableAt
  have hgdiff : DifferentiableAt ℂ g z :=
    (hg z (ball_subset_closedBall hz)).differentiableAt
  rw [(logDeriv_congr_nhds hfactor_nhds).self_of_nhds]
  have hmul := logDeriv_mul z (by
    exact (mul_ne_zero_iff.mp hfacz).1) hgne_z hPdiff hgdiff
  change logDeriv
      (fun w : ℂ ↦ (∏ᶠ u, (w - u) ^ D u) * g w) z = _ at hmul
  rw [hmul]
  have hsubne : ∀ u ∈ S, z - u ≠ 0 := by
    intro u hu hzu
    have hzu' : z = u := sub_eq_zero.mp hzu
    have hDne : D u ≠ 0 := by simpa [S] using hu
    have hDz : D z = 0 := by
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hF (ball_subset_closedBall hz)]
      have hzero := (hF z (ball_subset_closedBall hz)).analyticOrderAt_eq_zero.mpr hFz
      simp [hzero]
    exact hDne (hzu' ▸ hDz)
  have hprodlog :
      logDeriv (fun w : ℂ ↦ ∏ᶠ u, (w - u) ^ D u) z =
        ∑ u ∈ S, logDeriv (fun w : ℂ ↦ (w - u) ^ D u) z := by
    rw [hfinprod]
    have hprod := logDeriv_prod (s := S)
      (f := fun u (w : ℂ) ↦ (w - u) ^ D u) (x := z)
      (fun u hu ↦ by
        rw [Finset.prod_ne_zero_iff] at hprodne
        exact hprodne u hu)
      (fun u hu ↦
        (by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ w - u) z).zpow
          (Or.inl (hsubne u hu)))
    have hfun : (∏ u ∈ S, fun w : ℂ ↦ (w - u) ^ D u) =
        (fun w : ℂ ↦ ∏ u ∈ S, (w - u) ^ D u) := by
      funext w
      simp
    rw [← hfun]
    exact hprod
  rw [hprodlog]
  have hterm : ∀ u ∈ S,
      logDeriv (fun w : ℂ ↦ (w - u) ^ D u) z =
        (D u : ℂ) * (z - u)⁻¹ := by
    intro u hu
    rw [logDeriv_fun_zpow (by fun_prop :
      DifferentiableAt ℂ (fun w : ℂ ↦ w - u) z)]
    simp [logDeriv_apply]
  rw [Finset.sum_congr rfl hterm]
  rw [finsum_eq_sum_of_support_subset (s := S)]
  intro u hu
  change (D u : ℂ) * (z - u)⁻¹ ≠ 0 at hu
  have hDu : D u ≠ 0 := by
    intro hzero
    apply hu
    rw [hzero]
    simp
  simpa [S] using hDu

end

end MeyerProblem.Appendix
