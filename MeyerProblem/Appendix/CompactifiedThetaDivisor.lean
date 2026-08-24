import MeyerProblem.Appendix.GlobalDivisor
import MeyerProblem.Appendix.GlobalValence
import MeyerProblem.Appendix.ThetaOrbifold

/-!
# The finite divisor on the compactified theta quotient

This module passes from pointwise zeros on the upper half-plane to genuine projective
theta-group orbits.  The construction keeps the two cusps separate from the interior orbit
space and uses the proved projective stabilizer at `i`; it does not assume the valence equality.
-/

namespace MeyerProblem.Appendix

noncomputable section

open Complex Filter Set Topology
open scoped ENat MatrixGroups Pointwise Topology UpperHalfPlane

/-! ## Interior orbit space -/

/-- The interior of the theta quotient, as the orbit quotient for the faithful projective
theta action. -/
abbrev ThetaInteriorOrbit : Type :=
  MulAction.orbitRel.Quotient thetaProjectiveGroup UpperHalfPlane

/-- The projective theta orbit represented by an upper-half-plane point. -/
def thetaInteriorOrbit (z : UpperHalfPlane) : ThetaInteriorOrbit :=
  Quotient.mk'' z

@[simp]
theorem thetaInteriorOrbit_smul (g : thetaProjectiveGroup) (z : UpperHalfPlane) :
    thetaInteriorOrbit (g • z) = thetaInteriorOrbit z :=
  MulAction.orbitRel.Quotient.quotient_smul_eq

/-! ## Invariance of analytic order -/

/-- Translation by two preserves the analytic order of the rescaled form. -/
theorem analyticOrderAt_thetaComplexRescaledFun_translate_two
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) :
    analyticOrderAt (thetaComplexRescaledFun f) (((z : ℂ) + 2)) =
      analyticOrderAt (thetaComplexRescaledFun f) (z : ℂ) := by
  let t : ℂ → ℂ := fun w ↦ w + 2
  have htAnalytic : AnalyticAt ℂ t (z : ℂ) := by
    dsimp [t]
    fun_prop
  have htDeriv : deriv t (z : ℂ) ≠ 0 := by
    simp [t]
  have hcomp :
      analyticOrderAt (thetaComplexRescaledFun f ∘ t) (z : ℂ) =
        analyticOrderAt (thetaComplexRescaledFun f) (t (z : ℂ)) :=
    analyticOrderAt_comp_of_deriv_ne_zero htAnalytic htDeriv
  rw [← hcomp]
  have hlocal :
      (thetaComplexRescaledFun f ∘ t) =ᶠ[𝓝 (z : ℂ)]
        (fun w ↦ Complex.exp
          (2 * (Real.pi : ℂ) * Complex.I * theta) * thetaComplexRescaledFun f w) := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    let uw : UpperHalfPlane := ⟨w, hw⟩
    have h := thetaRescaledFun_translate_two f uw
    change thetaComplexRescaledFun f (w + 2) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * theta) *
        thetaComplexRescaledFun f w
    have hwcoe : w = (uw : ℂ) := rfl
    rw [hwcoe]
    rw [show (uw : ℂ) + 2 = (((2 : ℝ) +ᵥ uw : UpperHalfPlane) : ℂ) by
      simp [UpperHalfPlane.coe_vadd, add_comm]]
    simpa only [thetaComplexRescaledFun_coe] using h
  rw [analyticOrderAt_congr hlocal]
  have hc : AnalyticAt ℂ
      (fun _ : ℂ ↦ Complex.exp
        (2 * (Real.pi : ℂ) * Complex.I * theta)) (z : ℂ) := by fun_prop
  have hfAnalytic : AnalyticAt ℂ (thetaComplexRescaledFun f) (z : ℂ) :=
    analyticOnNhd_thetaComplexRescaledFun f (z : ℂ) z.im_pos
  change analyticOrderAt
      ((fun _ : ℂ ↦ Complex.exp
        (2 * (Real.pi : ℂ) * Complex.I * theta)) * thetaComplexRescaledFun f)
        (z : ℂ) = _
  rw [analyticOrderAt_mul hc hfAnalytic]
  have hcOrder : analyticOrderAt
      (fun _ : ℂ ↦ Complex.exp
        (2 * (Real.pi : ℂ) * Complex.I * theta)) (z : ℂ) = 0 :=
    hc.analyticOrderAt_eq_zero.mpr (Complex.exp_ne_zero _)
  simp [hcOrder]

/-- Inversion preserves the analytic order of the rescaled form when the Fricke multiplier is
nonzero. -/
theorem analyticOrderAt_thetaComplexRescaledFun_inversion
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hepsilon : epsilon ≠ 0)
    (z : UpperHalfPlane) :
    analyticOrderAt (thetaComplexRescaledFun f) (thetaInversion z : ℂ) =
      analyticOrderAt (thetaComplexRescaledFun f) (z : ℂ) := by
  let s : ℂ → ℂ := fun w ↦ -w⁻¹
  have hsAnalytic : AnalyticAt ℂ s (z : ℂ) := by
    dsimp [s]
    exact (analyticAt_id.inv z.ne_zero).neg
  have hsDeriv : deriv s (z : ℂ) ≠ 0 := by
    have hz : (z : ℂ) ≠ 0 := z.ne_zero
    rw [show s = fun w : ℂ ↦ -(w⁻¹) by rfl]
    simp [deriv_inv, hz]
  have hcomp :
      analyticOrderAt (thetaComplexRescaledFun f ∘ s) (z : ℂ) =
        analyticOrderAt (thetaComplexRescaledFun f) (s (z : ℂ)) :=
    analyticOrderAt_comp_of_deriv_ne_zero hsAnalytic hsDeriv
  have hsValue : s (z : ℂ) = (thetaInversion z : ℂ) := by
    rfl
  rw [← hsValue, ← hcomp]
  let a : ℂ → ℂ := fun w ↦
    epsilon * rightHalfPower (-Complex.I * w) kappa
  have haAnalytic : AnalyticAt ℂ a (z : ℂ) := by
    have hright : -Complex.I * (z : ℂ) ∈ rightHalfPlaneSet :=
      thetaInversionArgument_mem z
    have hopen : IsOpen rightHalfPlaneSet := by
      exact isOpen_lt continuous_const Complex.continuous_re
    have hpow : AnalyticAt ℂ (fun w : ℂ ↦ rightHalfPower w kappa)
        (-Complex.I * (z : ℂ)) :=
      (differentiableOn_rightHalfPower kappa).analyticAt
        (hopen.mem_nhds hright)
    dsimp [a]
    fun_prop
  have haNe : a (z : ℂ) ≠ 0 := by
    exact mul_ne_zero hepsilon
      (rightHalfPower_ne_zero (thetaInversionArgument_mem z) kappa)
  have hlocal :
      (thetaComplexRescaledFun f ∘ s) =ᶠ[𝓝 (z : ℂ)]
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
  rw [analyticOrderAt_congr hlocal]
  have hfAnalytic : AnalyticAt ℂ (thetaComplexRescaledFun f) (z : ℂ) :=
    analyticOnNhd_thetaComplexRescaledFun f (z : ℂ) z.im_pos
  change analyticOrderAt (a * thetaComplexRescaledFun f) (z : ℂ) = _
  rw [analyticOrderAt_mul haAnalytic hfAnalytic,
    haAnalytic.analyticOrderAt_eq_zero.mpr haNe, zero_add]

/-- The analytic order is invariant under every integral theta-group transformation. -/
theorem analyticOrderAt_thetaComplexRescaledFun_ThetaGroup
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hepsilon : epsilon ≠ 0)
    (gamma : SL(2, ℤ)) (hgamma : gamma ∈ ThetaGroup)
    (z : UpperHalfPlane) :
    analyticOrderAt (thetaComplexRescaledFun f) ((gamma • z : UpperHalfPlane) : ℂ) =
      analyticOrderAt (thetaComplexRescaledFun f) (z : ℂ) := by
  let P : SL(2, ℤ) → Prop := fun g ↦ ∀ w : UpperHalfPlane,
    analyticOrderAt (thetaComplexRescaledFun f) ((g • w : UpperHalfPlane) : ℂ) =
      analyticOrderAt (thetaComplexRescaledFun f) (w : ℂ)
  apply ThetaGroup.induction_on gamma hgamma (P := P)
  · intro w
    rw [← thetaInversion_eq_S_smul]
    exact analyticOrderAt_thetaComplexRescaledFun_inversion f hepsilon w
  · intro w
    rw [T_sq_smul]
    rw [show (((2 : ℝ) +ᵥ w : UpperHalfPlane) : ℂ) = (w : ℂ) + 2 by
      simp [UpperHalfPlane.coe_vadd, add_comm]]
    exact analyticOrderAt_thetaComplexRescaledFun_translate_two f w
  · intro w
    simp
  · intro a b ha hb w
    rw [mul_smul, ha (b • w), hb w]
  · intro a ha w
    have h := ha (a⁻¹ • w)
    rw [smul_inv_smul] at h
    exact h.symm

/-- Analytic order is invariant under the faithful projective theta action. -/
theorem analyticOrderAt_thetaComplexRescaledFun_projective_smul
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hepsilon : epsilon ≠ 0)
    (g : thetaProjectiveGroup) (z : UpperHalfPlane) :
    analyticOrderAt (thetaComplexRescaledFun f)
        ((g • z : UpperHalfPlane) : ℂ) =
      analyticOrderAt (thetaComplexRescaledFun f) (z : ℂ) := by
  have hg := g.property
  change (g : Equiv.Perm UpperHalfPlane) ∈ ThetaGroup.map thetaActionHom at hg
  rw [Subgroup.mem_map] at hg
  obtain ⟨gamma, hgamma, hmap⟩ := hg
  have horder := analyticOrderAt_thetaComplexRescaledFun_ThetaGroup
    f hepsilon gamma hgamma z
  have hpoint : g • z = gamma • z := by
    change (g : Equiv.Perm UpperHalfPlane) z = gamma • z
    rw [← hmap]
    rfl
  rw [hpoint]
  exact horder

/-- The natural analytic multiplicity is invariant under the projective theta action. -/
theorem thetaInteriorOrder_projective_smul
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hepsilon : epsilon ≠ 0) (g : thetaProjectiveGroup)
    (z : UpperHalfPlane) :
    thetaInteriorOrder f hf (g • z) = thetaInteriorOrder f hf z := by
  unfold thetaInteriorOrder
  rw [analyticOrderAt_thetaComplexRescaledFun_projective_smul f hepsilon g z]

/-- The interior multiplicity descended to a well-defined function on projective theta orbits. -/
def thetaInteriorOrbitOrder
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hepsilon : epsilon ≠ 0) : ThetaInteriorOrbit → ℕ :=
  fun q ↦ Quotient.liftOn' q (thetaInteriorOrder f hf) fun a b hab ↦ by
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hab
    exact thetaInteriorOrder_projective_smul f hf hepsilon g b

@[simp]
theorem thetaInteriorOrbitOrder_mk
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hepsilon : epsilon ≠ 0) (z : UpperHalfPlane) :
    thetaInteriorOrbitOrder f hf hepsilon (thetaInteriorOrbit z) =
      thetaInteriorOrder f hf z :=
  rfl

/-! ## A compactification type and its divisor coefficient -/

/-- The set-theoretic compactification used by the valence divisor: the two proved cusp classes
and the genuine projective interior orbit quotient. -/
inductive ThetaCompactifiedOrbit where
  | cuspInfinity
  | cuspOne
  | interior (q : ThetaInteriorOrbit)

/-- The distinguished elliptic orbit. -/
def thetaEllipticOrbit : ThetaInteriorOrbit :=
  thetaInteriorOrbit UpperHalfPlane.I

/-- The divisor coefficient at every point of the compactified quotient.  The elliptic orbit is
weighted by its exact order-two stabilizer; every other interior orbit carries its descended
analytic order.  This is a coefficient function, not a valence equality. -/
def thetaCompactifiedDivisorOrder
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hepsilon : epsilon ≠ 0) (delta : ℝ) :
    ThetaCompactifiedOrbit → ℝ := by
  classical
  intro p
  cases p with
  | cuspInfinity => exact thetaInfinityOrder f hf
  | cuspOne => exact thetaCuspOneOrder f delta
  | interior q =>
      exact if q = thetaEllipticOrbit then thetaEllipticOrbifoldOrder f hf
        else thetaInteriorOrbitOrder f hf hepsilon q

@[simp]
theorem thetaCompactifiedDivisorOrder_cuspInfinity
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hepsilon : epsilon ≠ 0) (delta : ℝ) :
    thetaCompactifiedDivisorOrder f hf hepsilon delta
        .cuspInfinity = thetaInfinityOrder f hf :=
  rfl

@[simp]
theorem thetaCompactifiedDivisorOrder_cuspOne
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hepsilon : epsilon ≠ 0) (delta : ℝ) :
    thetaCompactifiedDivisorOrder f hf hepsilon delta
        .cuspOne = thetaCuspOneOrder f delta :=
  rfl

@[simp]
theorem thetaCompactifiedDivisorOrder_elliptic
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hepsilon : epsilon ≠ 0) (delta : ℝ) :
    thetaCompactifiedDivisorOrder f hf hepsilon delta
        (.interior thetaEllipticOrbit) = thetaEllipticOrbifoldOrder f hf := by
  simp [thetaCompactifiedDivisorOrder]

/-! ## The finite strict-region orbit divisor -/

/-- Strict-region zeros, kept in the upper-half-plane type before passing to projective orbits. -/
def thetaStrictInteriorZeros
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) : Set UpperHalfPlane :=
  {z | z ∈ thetaFundamentalDomainOpen ∧ thetaRescaledFun f z = 0}

/-- Projective orbit representatives are unique in the strict theta region. -/
theorem thetaInteriorOrbit_injOn_thetaFundamentalDomainOpen :
    Set.InjOn thetaInteriorOrbit thetaFundamentalDomainOpen := by
  intro z hz w hw hzw
  have hrel : MulAction.orbitRel thetaProjectiveGroup UpperHalfPlane z w :=
    Quotient.exact hzw
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hrel
  have gmem := g.property
  change (g : Equiv.Perm UpperHalfPlane) ∈ ThetaGroup.map thetaActionHom at gmem
  rw [Subgroup.mem_map] at gmem
  obtain ⟨gamma, hgamma, hmap⟩ := gmem
  have hgammaPoint : gamma • w = z := by
    rw [← hg]
    change gamma • w = (g : Equiv.Perm UpperHalfPlane) w
    rw [← hmap]
    rfl
  have hcentral := eq_one_or_neg_one_of_mem_thetaFundamentalDomainOpen
    gamma hgamma w hw (by simpa only [hgammaPoint] using hz)
  rcases hcentral with rfl | rfl <;> simpa using hgammaPoint.symm

/-- The strict-region zero set is finite as an upper-half-plane set. -/
theorem finite_thetaStrictInteriorZeros
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    (thetaStrictInteriorZeros f).Finite := by
  apply Set.Finite.of_finite_image (f := fun z : UpperHalfPlane ↦ (z : ℂ))
  · apply (finite_thetaStrictInteriorZeroSet f hf delta hkappa htheta hepsilon).subset
    rintro z ⟨w, hw, rfl⟩
    exact ⟨w.im_pos, hw.1.1, hw.1.2, by
      simpa only [thetaComplexRescaledFun_coe] using hw.2⟩
  · intro z _ w _ hzw
    exact UpperHalfPlane.ext hzw

/-- The finite set of projective zero orbits represented in the strict theta region. -/
def thetaStrictInteriorZeroOrbits
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) : Set ThetaInteriorOrbit :=
  thetaInteriorOrbit '' thetaStrictInteriorZeros f

theorem finite_thetaStrictInteriorZeroOrbits
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    (thetaStrictInteriorZeroOrbits f).Finite :=
  (finite_thetaStrictInteriorZeros f hf delta hkappa htheta hepsilon).image _

/-- The finite strict-region contribution, deduplicated at the projective-orbit level.  It is
deliberately not called the global interior mass: paired-boundary zero orbits require a half-open
boundary construction. -/
def thetaStrictInteriorOrbitMass
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hepsilon : epsilon ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) : ℝ :=
  ∑ q ∈ (finite_thetaStrictInteriorZeroOrbits
      f hf delta hkappa htheta hphase).toFinset,
    (thetaInteriorOrbitOrder f hf hepsilon q : ℝ)

/-! ## The global projective interior divisor -/

/-- Zeros represented in the closed theta region, before taking the projective quotient. -/
def thetaClosedInteriorZeros
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) : Set UpperHalfPlane :=
  {z | z ∈ thetaFundamentalDomain ∧ thetaRescaledFun f z = 0}

/-- Closed-region zero representatives form a finite set. -/
theorem finite_thetaClosedInteriorZeros
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    (thetaClosedInteriorZeros f).Finite := by
  apply Set.Finite.of_finite_image (f := fun z : UpperHalfPlane ↦ (z : ℂ))
  · apply (finite_thetaClosedInteriorZeroSet f hf delta hkappa htheta hepsilon).subset
    rintro z ⟨w, hw, rfl⟩
    exact ⟨w.im_pos, hw.1.1, hw.1.2, by
      simpa only [thetaComplexRescaledFun_coe] using hw.2⟩
  · intro z _ w _ hzw
    exact UpperHalfPlane.ext hzw

/-- Every theta-group transformation preserves the natural interior multiplicity. -/
theorem thetaInteriorOrder_ThetaGroup
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hepsilon : epsilon ≠ 0) (gamma : SL(2, ℤ)) (hgamma : gamma ∈ ThetaGroup)
    (z : UpperHalfPlane) :
    thetaInteriorOrder f hf (gamma • z) = thetaInteriorOrder f hf z := by
  unfold thetaInteriorOrder
  rw [analyticOrderAt_thetaComplexRescaledFun_ThetaGroup
    f hepsilon gamma hgamma z]

/-- A theta-group transformation carries zeros to zeros. -/
theorem thetaRescaledFun_eq_zero_ThetaGroup
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hepsilon : epsilon ≠ 0) (gamma : SL(2, ℤ)) (hgamma : gamma ∈ ThetaGroup)
    (z : UpperHalfPlane) (hz : thetaRescaledFun f z = 0) :
    thetaRescaledFun f (gamma • z) = 0 := by
  by_contra hne
  have hzeroOrder : thetaInteriorOrder f hf (gamma • z) = 0 :=
    (thetaInteriorOrder_eq_zero_iff f hf (gamma • z)).2 hne
  have hzOrder : thetaInteriorOrder f hf z = 0 := by
    rw [← thetaInteriorOrder_ThetaGroup f hf hepsilon gamma hgamma z]
    exact hzeroOrder
  exact ((thetaInteriorOrder_eq_zero_iff f hf z).1 hzOrder) hz

/-- All projective interior zero orbits, without choosing boundary representatives. -/
def thetaGlobalInteriorZeroOrbits
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) : Set ThetaInteriorOrbit :=
  thetaInteriorOrbit '' {z : UpperHalfPlane | thetaRescaledFun f z = 0}

/-- Orbit reduction identifies the global zero-orbit set with the image of the closed theta
region.  Thus paired vertical and unit-circle boundary representatives are deduplicated by the
quotient itself. -/
theorem thetaGlobalInteriorZeroOrbits_eq_closed_image
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hepsilon : epsilon ≠ 0) :
    thetaGlobalInteriorZeroOrbits f =
      thetaInteriorOrbit '' thetaClosedInteriorZeros f := by
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨gamma, hgamma, hmem⟩ :=
      exists_ThetaGroup_smul_mem_thetaFundamentalDomain z
    have hzero := thetaRescaledFun_eq_zero_ThetaGroup
      f hf hepsilon gamma hgamma z hz
    refine ⟨gamma • z, ⟨hmem, hzero⟩, ?_⟩
    let g : thetaProjectiveGroup :=
      ⟨thetaActionHom gamma, by
        change thetaActionHom gamma ∈ ThetaGroup.map thetaActionHom
        rw [Subgroup.mem_map]
        exact ⟨gamma, hgamma, rfl⟩⟩
    have hgz : g • z = gamma • z := rfl
    rw [← hgz, thetaInteriorOrbit_smul]
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz.2, rfl⟩

/-- The full projective interior zero divisor has finite support. -/
theorem finite_thetaGlobalInteriorZeroOrbits
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    (thetaGlobalInteriorZeroOrbits f).Finite := by
  have hepsilon : epsilon ≠ 0 := hphase.symm ▸ Complex.exp_ne_zero _
  rw [thetaGlobalInteriorZeroOrbits_eq_closed_image f hf hepsilon]
  exact (finite_thetaClosedInteriorZeros f hf delta hkappa htheta hphase).image _

/-- The nonelliptic projective interior zero orbits. -/
def thetaOtherInteriorZeroOrbits
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) : Set ThetaInteriorOrbit :=
  thetaGlobalInteriorZeroOrbits f \ {thetaEllipticOrbit}

/-- The genuine remaining interior divisor mass, with every projective orbit counted once. -/
def thetaOtherInteriorOrbitMass
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hepsilon : epsilon ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) : ℝ :=
  ∑ q ∈ ((finite_thetaGlobalInteriorZeroOrbits
      f hf delta hkappa htheta hphase).sdiff
        (t := {thetaEllipticOrbit})).toFinset,
    (thetaInteriorOrbitOrder f hf hepsilon q : ℝ)

/-- The global nonelliptic interior mass is nonnegative. -/
theorem thetaOtherInteriorOrbitMass_nonneg
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hepsilon : epsilon ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    0 ≤ thetaOtherInteriorOrbitMass
      f hf hepsilon delta hkappa htheta hphase := by
  unfold thetaOtherInteriorOrbitMass
  positivity

end

end MeyerProblem.Appendix
