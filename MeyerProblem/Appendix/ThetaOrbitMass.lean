import MeyerProblem.Appendix.ThetaHalfWeights

/-!
# The winding-weighted theta divisor

This file performs the finite bookkeeping between the zero set used by the generalized
argument principle and the projective divisor on the theta quotient.  In particular, zeros
which were added only to make the ambient analytic set finite are proved to have zero
contribution, rather than being discarded by an auxiliary certificate.

The remaining geometric input is isolated orbit-by-orbit: the closed theta polygon contains
one strict representative, two paired ordinary boundary representatives, or the single
elliptic representative `i`.  The companion winding module supplies those exact fiber weights.
-/

namespace MeyerProblem.Appendix

noncomputable section

open Complex Set
open TauCeti.Contour
open scoped MatrixGroups

/-- Classical decidable equality used for finite projective-orbit bookkeeping. -/
local instance : DecidableEq ThetaInteriorOrbit := Classical.decEq _

/-- Classical decidable equality used for finite upper-half-plane zero sets. -/
local instance : DecidableEq UpperHalfPlane := Classical.decEq _

/-! ## Canonical representatives of closed-polygon points -/

private theorem thetaOrbitMass_neg_two_vadd_mem_halfOpen
    (z : UpperHalfPlane) (hz : z ∈ thetaFundamentalDomain) (hre : z.re = 1) :
    (-2 : ℝ) +ᵥ z ∈ thetaHalfOpenFundamentalDomain := by
  have hcoe : (((-2 : ℝ) +ᵥ z : UpperHalfPlane) : ℂ) = (z : ℂ) - 2 := by
    simp [UpperHalfPlane.coe_vadd]
    ring
  have hre' : ((-2 : ℝ) +ᵥ z : UpperHalfPlane).re = -1 := by
    norm_num [UpperHalfPlane.vadd_re, hre]
  have hnorm : ‖(((-2 : ℝ) +ᵥ z : UpperHalfPlane) : ℂ)‖ = ‖(z : ℂ)‖ := by
    rw [hcoe, Complex.norm_def, Complex.norm_def]
    congr 1
    simp [Complex.normSq_apply, hre]
    ring
  refine ⟨⟨by simp [hre'], ?_⟩, by linarith, Or.inr (by linarith)⟩
  rw [hnorm]
  exact hz.2

private theorem thetaOrbitMass_inversion_re_of_unit_norm
    (z : UpperHalfPlane) (hnorm : ‖(z : ℂ)‖ = 1) :
    (thetaInversion z).re = -z.re := by
  have hnormSq : Complex.normSq (z : ℂ) = 1 := by
    rw [← Complex.sq_norm, hnorm]
    norm_num
  change (-((z : ℂ)⁻¹)).re = -z.re
  simp [Complex.inv_re, hnormSq]

private theorem thetaOrbitMass_inversion_mem_halfOpen
    (z : UpperHalfPlane) (hnorm : ‖(z : ℂ)‖ = 1) (hre : 0 < z.re) :
    thetaInversion z ∈ thetaHalfOpenFundamentalDomain := by
  have hmem := thetaInversion_unit_arc_mem hnorm
  have hre' := thetaOrbitMass_inversion_re_of_unit_norm z hnorm
  exact ⟨hmem, by linarith, Or.inr (by linarith)⟩

theorem thetaInteriorOrbit_neg_two_vadd (z : UpperHalfPlane) :
    thetaInteriorOrbit ((-2 : ℝ) +ᵥ z) = thetaInteriorOrbit z := by
  let g : thetaProjectiveGroup :=
    ⟨thetaActionHom ((Modular.T ^ 2)⁻¹), by
      change thetaActionHom ((Modular.T ^ 2)⁻¹) ∈ ThetaGroup.map thetaActionHom
      exact Subgroup.mem_map.mpr
        ⟨(Modular.T ^ 2)⁻¹, ThetaGroup.inv_mem T_sq_mem_ThetaGroup, rfl⟩⟩
  have hgz : g • z = (-2 : ℝ) +ᵥ z := by
    change (Modular.T ^ 2)⁻¹ • z = (-2 : ℝ) +ᵥ z
    simpa [inv_smul_eq_iff] using
      (show Modular.T ^ 2 • ((-2 : ℝ) +ᵥ z) = z by
        rw [T_sq_smul]
        simp).symm
  rw [← hgz, thetaInteriorOrbit_smul]

theorem thetaInteriorOrbit_thetaInversion (z : UpperHalfPlane) :
    thetaInteriorOrbit (thetaInversion z) = thetaInteriorOrbit z := by
  let g : thetaProjectiveGroup := thetaSProjectiveElement
  have hgz : g • z = thetaInversion z := by
    change thetaSProjective z = thetaInversion z
    exact thetaSProjective_apply z
  rw [← hgz, thetaInteriorOrbit_smul]

/-- Move only the discarded right vertical edge and right unit arc to the selected half-open
representative. -/
def thetaClosedCanonicalRepresentative (z : UpperHalfPlane) : UpperHalfPlane :=
  if z.re = 1 then (-2 : ℝ) +ᵥ z
  else if ‖(z : ℂ)‖ = 1 ∧ 0 < z.re then thetaInversion z
  else z

theorem thetaClosedCanonicalRepresentative_mem
    (z : UpperHalfPlane) (hz : z ∈ thetaFundamentalDomain) :
    thetaClosedCanonicalRepresentative z ∈ thetaHalfOpenFundamentalDomain := by
  by_cases hre : z.re = 1
  · simp only [thetaClosedCanonicalRepresentative, ite_eq_left hre]
    exact thetaOrbitMass_neg_two_vadd_mem_halfOpen z hz hre
  · rw [thetaClosedCanonicalRepresentative, ite_eq_right hre]
    by_cases harc : ‖(z : ℂ)‖ = 1 ∧ 0 < z.re
    · rw [ite_eq_left harc]
      exact thetaOrbitMass_inversion_mem_halfOpen z harc.1 harc.2
    · rw [ite_eq_right harc]
      refine ⟨hz, lt_of_le_of_ne (thetaFundamentalDomain_re_bounds hz).2
        hre, ?_⟩
      rcases eq_or_lt_of_le hz.2 with hnorm | hnorm
      · exact Or.inr (le_of_not_gt fun hpos ↦ harc ⟨hnorm.symm, hpos⟩)
      · exact Or.inl hnorm

theorem thetaInteriorOrbit_thetaClosedCanonicalRepresentative
    (z : UpperHalfPlane) :
    thetaInteriorOrbit (thetaClosedCanonicalRepresentative z) = thetaInteriorOrbit z := by
  by_cases hre : z.re = 1
  · simp only [thetaClosedCanonicalRepresentative, ite_eq_left hre]
    exact thetaInteriorOrbit_neg_two_vadd z
  · rw [thetaClosedCanonicalRepresentative, ite_eq_right hre]
    by_cases harc : ‖(z : ℂ)‖ = 1 ∧ 0 < z.re
    · rw [ite_eq_left harc]
      exact thetaInteriorOrbit_thetaInversion z
    · rw [ite_eq_right harc]

@[simp]
theorem thetaClosedCanonicalRepresentative_eq_self_of_mem_halfOpen
    (z : UpperHalfPlane) (hz : z ∈ thetaHalfOpenFundamentalDomain) :
    thetaClosedCanonicalRepresentative z = z := by
  have hre : z.re ≠ 1 := ne_of_lt hz.2.1
  rw [thetaClosedCanonicalRepresentative, ite_eq_right hre]
  have harc : ¬(‖(z : ℂ)‖ = 1 ∧ 0 < z.re) := by
    rintro ⟨hnorm, hpos⟩
    rcases hz.2.2 with hnorm' | hre'
    · linarith
    · linarith
  rw [ite_eq_right harc]

/-- Two points in the closed theta polygon lie in the same projective orbit exactly only after
their explicitly selected representatives agree. -/
theorem thetaClosedCanonicalRepresentative_eq_of_orbit_eq
    (z w : UpperHalfPlane) (hz : z ∈ thetaFundamentalDomain)
    (hw : w ∈ thetaFundamentalDomain)
    (horbit : thetaInteriorOrbit z = thetaInteriorOrbit w) :
    thetaClosedCanonicalRepresentative z = thetaClosedCanonicalRepresentative w := by
  apply thetaInteriorOrbit_injOn_thetaHalfOpenFundamentalDomain
    (thetaClosedCanonicalRepresentative_mem z hz)
    (thetaClosedCanonicalRepresentative_mem w hw)
  rw [thetaInteriorOrbit_thetaClosedCanonicalRepresentative,
    thetaInteriorOrbit_thetaClosedCanonicalRepresentative, horbit]

/-- A closed-polygon representative of the orbit of a selected point is either that point, its
paired right vertical representative, or its paired right unit-arc representative. -/
theorem eq_or_eq_verticalPartner_or_eq_arcPartner_of_orbit_eq
    (z w : UpperHalfPlane) (hz : z ∈ thetaFundamentalDomain)
    (hw : w ∈ thetaHalfOpenFundamentalDomain)
    (horbit : thetaInteriorOrbit z = thetaInteriorOrbit w) :
    z = w ∨
      (w.re = -1 ∧ z = (2 : ℝ) +ᵥ w) ∨
      (‖(w : ℂ)‖ = 1 ∧ w.re < 0 ∧ z = thetaInversion w) := by
  have hcanonical : thetaClosedCanonicalRepresentative z = w := by
    rw [← thetaClosedCanonicalRepresentative_eq_self_of_mem_halfOpen w hw]
    exact thetaClosedCanonicalRepresentative_eq_of_orbit_eq z w hz hw.1 horbit
  by_cases hre : z.re = 1
  · have hpair : (-2 : ℝ) +ᵥ z = w := by
      simpa only [thetaClosedCanonicalRepresentative, ite_eq_left hre] using hcanonical
    have hwre : w.re = -1 := by
      have := congrArg (fun u : UpperHalfPlane ↦ u.re) hpair
      simp only [UpperHalfPlane.vadd_re, hre] at this
      linarith
    have hzpair : z = (2 : ℝ) +ᵥ w := by
      have := congrArg (fun u : UpperHalfPlane ↦ (2 : ℝ) +ᵥ u) hpair
      simpa [vadd_vadd] using this
    exact Or.inr (Or.inl ⟨hwre, hzpair⟩)
  · rw [thetaClosedCanonicalRepresentative, ite_eq_right hre] at hcanonical
    by_cases harc : ‖(z : ℂ)‖ = 1 ∧ 0 < z.re
    · rw [ite_eq_left harc] at hcanonical
      have hzpair : z = thetaInversion w := by
        calc
          z = thetaInversion (thetaInversion z) := (thetaInversion_involutive z).symm
          _ = thetaInversion w := congrArg thetaInversion hcanonical
      have hwnorm : ‖(w : ℂ)‖ = 1 := by
        rw [← hcanonical]
        exact thetaInversion_preserves_unit_norm harc.1
      have hwre : w.re < 0 := by
        rw [← hcanonical, thetaOrbitMass_inversion_re_of_unit_norm z harc.1]
        linarith
      exact Or.inr (Or.inr ⟨hwnorm, hwre, hzpair⟩)
    · rw [ite_eq_right harc] at hcanonical
      exact Or.inl hcanonical

theorem two_vadd_mem_thetaFundamentalDomain_of_re_eq_neg_one
    (z : UpperHalfPlane) (hz : z ∈ thetaFundamentalDomain) (hre : z.re = -1) :
    (2 : ℝ) +ᵥ z ∈ thetaFundamentalDomain := by
  have hcoe : (((2 : ℝ) +ᵥ z : UpperHalfPlane) : ℂ) = (z : ℂ) + 2 := by
    simp [UpperHalfPlane.coe_vadd]
    ring
  have hre' : ((2 : ℝ) +ᵥ z : UpperHalfPlane).re = 1 := by
    norm_num [UpperHalfPlane.vadd_re, hre]
  have hnorm : ‖(((2 : ℝ) +ᵥ z : UpperHalfPlane) : ℂ)‖ = ‖(z : ℂ)‖ := by
    rw [hcoe, Complex.norm_def, Complex.norm_def]
    congr 1
    simp [Complex.normSq_apply, hre]
    ring
  refine ⟨by simp [hre'], ?_⟩
  rw [hnorm]
  exact hz.2

theorem thetaInteriorOrbit_two_vadd (z : UpperHalfPlane) :
    thetaInteriorOrbit ((2 : ℝ) +ᵥ z) = thetaInteriorOrbit z := by
  let g : thetaProjectiveGroup :=
    ⟨thetaActionHom (Modular.T ^ 2), by
      change thetaActionHom (Modular.T ^ 2) ∈ ThetaGroup.map thetaActionHom
      exact Subgroup.mem_map.mpr ⟨Modular.T ^ 2, T_sq_mem_ThetaGroup, rfl⟩⟩
  have hgz : g • z = (2 : ℝ) +ᵥ z := by
    change Modular.T ^ 2 • z = (2 : ℝ) +ᵥ z
    exact T_sq_smul z
  rw [← hgz, thetaInteriorOrbit_smul]

theorem eq_I_of_norm_eq_one_of_re_eq_zero
    (z : UpperHalfPlane) (hnorm : ‖(z : ℂ)‖ = 1) (hre : z.re = 0) :
    z = UpperHalfPlane.I := by
  have hnormSq : Complex.normSq (z : ℂ) = 1 := by
    rw [← Complex.sq_norm, hnorm]
    norm_num
  have himsq : z.im ^ 2 = 1 := by
    rw [Complex.normSq_apply] at hnormSq
    simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at hnormSq
    rw [hre] at hnormSq
    norm_num at hnormSq
    nlinarith [hnormSq]
  have him : z.im = 1 := by nlinarith [z.im_pos]
  apply UpperHalfPlane.ext
  apply Complex.ext
  · simpa using hre
  · simpa using him

private theorem one_lt_norm_of_re_eq_neg_one (z : UpperHalfPlane) (hre : z.re = -1) :
    1 < ‖(z : ℂ)‖ := by
  apply Complex.one_lt_normSq_iff.mp
  rw [Complex.normSq_apply]
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hre]
  nlinarith [z.im_pos]

private theorem one_lt_norm_of_re_eq_one (z : UpperHalfPlane) (hre : z.re = 1) :
    1 < ‖(z : ℂ)‖ := by
  apply Complex.one_lt_normSq_iff.mp
  rw [Complex.normSq_apply]
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hre]
  nlinarith [z.im_pos]

/-! ## Exact closed-representative fibers -/

theorem thetaClosedInteriorZeros_orbitFiber_eq_single_of_strict
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta))
    (w : UpperHalfPlane) (hw : w ∈ thetaHalfOpenInteriorZeros f)
    (hre : |w.re| < 1) (hnorm : 1 < ‖(w : ℂ)‖) :
    (finite_thetaClosedInteriorZeros f hf delta hkappa htheta hphase).toFinset.filter
        (fun z ↦ thetaInteriorOrbit z = thetaInteriorOrbit w) = {w} := by
  classical
  ext z
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hz, horbit⟩
    have hzSet : z ∈ thetaClosedInteriorZeros f := by simpa using hz
    rcases eq_or_eq_verticalPartner_or_eq_arcPartner_of_orbit_eq
        z w hzSet.1 hw.1 horbit with hzw | hvertical | harc
    · exact hzw
    · have := (abs_lt.mp hre).1
      linarith [hvertical.1]
    · linarith [harc.1]
  · intro hzw
    subst z
    refine ⟨?_, rfl⟩
    exact (Set.Finite.mem_toFinset
      (finite_thetaClosedInteriorZeros f hf delta hkappa htheta hphase)).2
        ⟨hw.1.1, hw.2⟩

theorem thetaClosedInteriorZeros_orbitFiber_eq_pair_of_re_eq_neg_one
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hepsilon : epsilon ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta))
    (w : UpperHalfPlane) (hw : w ∈ thetaHalfOpenInteriorZeros f)
    (hre : w.re = -1) :
    (finite_thetaClosedInteriorZeros f hf delta hkappa htheta hphase).toFinset.filter
        (fun z ↦ thetaInteriorOrbit z = thetaInteriorOrbit w) =
      {w, (2 : ℝ) +ᵥ w} := by
  classical
  let p : UpperHalfPlane := (2 : ℝ) +ᵥ w
  have hpDomain : p ∈ thetaFundamentalDomain :=
    two_vadd_mem_thetaFundamentalDomain_of_re_eq_neg_one w hw.1.1 hre
  have hpZero : thetaRescaledFun f p = 0 := by
    have h := thetaRescaledFun_eq_zero_ThetaGroup
      f hf hepsilon (Modular.T ^ 2) T_sq_mem_ThetaGroup w hw.2
    change thetaRescaledFun f ((2 : ℝ) +ᵥ w) = 0
    rw [← T_sq_smul]
    exact h
  have hpSet : p ∈ thetaClosedInteriorZeros f := ⟨hpDomain, hpZero⟩
  have hpOrbit : thetaInteriorOrbit p = thetaInteriorOrbit w := by
    exact thetaInteriorOrbit_two_vadd w
  ext z
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hz, horbit⟩
    have hzSet : z ∈ thetaClosedInteriorZeros f := by simpa using hz
    rcases eq_or_eq_verticalPartner_or_eq_arcPartner_of_orbit_eq
        z w hzSet.1 hw.1 horbit with hzw | hvertical | harc
    · exact Or.inl hzw
    · exact Or.inr hvertical.2
    · have hgt := one_lt_norm_of_re_eq_neg_one w hre
      linarith [harc.1]
  · rintro (hzw | hzp)
    · subst z
      refine ⟨?_, rfl⟩
      exact (Set.Finite.mem_toFinset
        (finite_thetaClosedInteriorZeros f hf delta hkappa htheta hphase)).2
          ⟨hw.1.1, hw.2⟩
    · subst z
      refine ⟨?_, hpOrbit⟩
      change p ∈ (finite_thetaClosedInteriorZeros
        f hf delta hkappa htheta hphase).toFinset
      simpa using hpSet

theorem thetaClosedInteriorZeros_orbitFiber_eq_pair_of_unitArc
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta))
    (w : UpperHalfPlane) (hw : w ∈ thetaHalfOpenInteriorZeros f)
    (hnorm : ‖(w : ℂ)‖ = 1) :
    (finite_thetaClosedInteriorZeros f hf delta hkappa htheta hphase).toFinset.filter
        (fun z ↦ thetaInteriorOrbit z = thetaInteriorOrbit w) =
      {w, thetaInversion w} := by
  classical
  let p : UpperHalfPlane := thetaInversion w
  have hpDomain : p ∈ thetaFundamentalDomain := thetaInversion_unit_arc_mem hnorm
  have hpZero : thetaRescaledFun f p = 0 := by
    change thetaRescaledFun f (thetaInversion w) = 0
    rw [thetaRescaledFun_inversion, hw.2, mul_zero]
  have hpSet : p ∈ thetaClosedInteriorZeros f := ⟨hpDomain, hpZero⟩
  have hpOrbit : thetaInteriorOrbit p = thetaInteriorOrbit w := by
    exact thetaInteriorOrbit_thetaInversion w
  ext z
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hz, horbit⟩
    have hzSet : z ∈ thetaClosedInteriorZeros f := by simpa using hz
    rcases eq_or_eq_verticalPartner_or_eq_arcPartner_of_orbit_eq
        z w hzSet.1 hw.1 horbit with hzw | hvertical | harc
    · exact Or.inl hzw
    · have hgt := one_lt_norm_of_re_eq_neg_one w hvertical.1
      linarith
    · exact Or.inr harc.2.2
  · rintro (hzw | hzp)
    · subst z
      refine ⟨?_, rfl⟩
      exact (Set.Finite.mem_toFinset
        (finite_thetaClosedInteriorZeros f hf delta hkappa htheta hphase)).2
          ⟨hw.1.1, hw.2⟩
    · subst z
      refine ⟨?_, hpOrbit⟩
      change p ∈ (finite_thetaClosedInteriorZeros
        f hf delta hkappa htheta hphase).toFinset
      simpa using hpSet

theorem thetaClosedInteriorZeros_ellipticOrbitFiber_eq_single
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta))
    (hzero : thetaRescaledFun f UpperHalfPlane.I = 0) :
    (finite_thetaClosedInteriorZeros f hf delta hkappa htheta hphase).toFinset.filter
        (fun z ↦ thetaInteriorOrbit z = thetaEllipticOrbit) =
      {UpperHalfPlane.I} := by
  classical
  ext z
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hz, horbit⟩
    have hzSet : z ∈ thetaClosedInteriorZeros f := by simpa using hz
    rcases eq_or_eq_verticalPartner_or_eq_arcPartner_of_orbit_eq
        z UpperHalfPlane.I hzSet.1
          UpperHalfPlane.I_mem_thetaHalfOpenFundamentalDomain horbit with
      hzI | hvertical | harc
    · exact hzI
    · norm_num at hvertical
    · norm_num at harc
  · intro hzI
    subst z
    refine ⟨?_, rfl⟩
    have hmem : UpperHalfPlane.I ∈ thetaClosedInteriorZeros f :=
      ⟨UpperHalfPlane.I_mem_thetaHalfOpenFundamentalDomain.1, hzero⟩
    exact (Set.Finite.mem_toFinset
      (finite_thetaClosedInteriorZeros f hf delta hkappa htheta hphase)).2 hmem

/-! ## The algebraic half-weight on the closed polygon -/

/-- The coefficient assigned to a closed theta-polygon representative: ordinary interior
points have coefficient one, while either paired boundary has coefficient one half.  The point
`i` lies on the unit arc and therefore also receives coefficient one half. -/
def thetaClosedRepresentativeWeight (z : UpperHalfPlane) : ℂ :=
  if z.re = -1 ∨ z.re = 1 ∨ ‖(z : ℂ)‖ = 1 then (1 / 2 : ℂ) else 1

@[simp]
theorem thetaClosedRepresentativeWeight_I :
    thetaClosedRepresentativeWeight UpperHalfPlane.I = (1 / 2 : ℂ) := by
  simp [thetaClosedRepresentativeWeight]

theorem thetaClosedRepresentativeWeight_of_re_eq_neg_one
    (z : UpperHalfPlane) (hz : z.re = -1) :
    thetaClosedRepresentativeWeight z = (1 / 2 : ℂ) := by
  simp [thetaClosedRepresentativeWeight, hz]

theorem thetaClosedRepresentativeWeight_of_re_eq_one
    (z : UpperHalfPlane) (hz : z.re = 1) :
    thetaClosedRepresentativeWeight z = (1 / 2 : ℂ) := by
  simp [thetaClosedRepresentativeWeight, hz]

theorem thetaClosedRepresentativeWeight_of_norm_eq_one
    (z : UpperHalfPlane) (hz : ‖(z : ℂ)‖ = 1) :
    thetaClosedRepresentativeWeight z = (1 / 2 : ℂ) := by
  simp [thetaClosedRepresentativeWeight, hz]

theorem thetaClosedRepresentativeWeight_eq_one_of_strict
    (z : UpperHalfPlane) (hre : |z.re| < 1) (hnorm : 1 < ‖(z : ℂ)‖) :
    thetaClosedRepresentativeWeight z = 1 := by
  rw [thetaClosedRepresentativeWeight, ite_eq_right]
  push Not
  exact ⟨by linarith [(abs_lt.mp hre).1], by linarith [(abs_lt.mp hre).2],
    ne_of_gt hnorm⟩

private theorem sum_thetaClosedInteriorZeros_eq_globalOrbifoldMass_of_fiber_aux
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hepsilon : epsilon ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta))
    (F : UpperHalfPlane → ℂ)
    (hfiber : ∀ q ∈ thetaGlobalInteriorZeroOrbits f,
      ∑ z ∈ (finite_thetaClosedInteriorZeros
          f hf delta hkappa htheta hphase).toFinset with
          thetaInteriorOrbit z = q, F z =
        if q = thetaEllipticOrbit then
          (thetaEllipticOrbifoldOrder f hf : ℂ)
        else (thetaInteriorOrbitOrder f hf hepsilon q : ℂ)) :
    ∑ z ∈ (finite_thetaClosedInteriorZeros
        f hf delta hkappa htheta hphase).toFinset, F z =
      (thetaGlobalInteriorOrbifoldMass
        f hf hepsilon delta hkappa htheta hphase : ℂ) := by
  classical
  have hmaps : ∀ z ∈ (finite_thetaClosedInteriorZeros
      f hf delta hkappa htheta hphase).toFinset,
      thetaInteriorOrbit z ∈ (finite_thetaGlobalInteriorZeroOrbits
        f hf delta hkappa htheta hphase).toFinset := by
    intro z hz
    have hzSet : z ∈ thetaClosedInteriorZeros f := by simpa using hz
    have horbit : thetaInteriorOrbit z ∈ thetaGlobalInteriorZeroOrbits f :=
      ⟨z, hzSet.2, rfl⟩
    simpa using horbit
  rw [← Finset.sum_fiberwise_of_maps_to hmaps F]
  unfold thetaGlobalInteriorOrbifoldMass
  push_cast
  apply Finset.sum_congr rfl
  intro q hq
  rw [hfiber q (by simpa using hq)]
  split_ifs <;> rfl

/-- Summing the explicit closed-polygon coefficients counts each nonelliptic projective orbit
once and the elliptic orbit with its stabilizer weight `1/2`.  This is the finite pairing and
reindexing step, independent of any contour normalization. -/
theorem sum_thetaClosedRepresentativeWeight_mul_order_eq_globalOrbifoldMass
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hepsilon : epsilon ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    ∑ z ∈ (finite_thetaClosedInteriorZeros
        f hf delta hkappa htheta hphase).toFinset,
      thetaClosedRepresentativeWeight z * (thetaInteriorOrder f hf z : ℂ) =
    (thetaGlobalInteriorOrbifoldMass
      f hf hepsilon delta hkappa htheta hphase : ℂ) := by
  apply sum_thetaClosedInteriorZeros_eq_globalOrbifoldMass_of_fiber_aux
    f hf hepsilon delta hkappa htheta hphase
  intro q hq
  obtain ⟨w, hw, hwo⟩ :=
    (thetaInteriorOrbit_bijOn_halfOpenZeros f hf hepsilon).surjOn hq
  subst q
  by_cases hqe : thetaInteriorOrbit w = thetaEllipticOrbit
  · have hwI : w = UpperHalfPlane.I := by
      apply thetaInteriorOrbit_injOn_thetaHalfOpenFundamentalDomain hw.1
        UpperHalfPlane.I_mem_thetaHalfOpenFundamentalDomain
      exact hqe
    have hIzero : thetaRescaledFun f UpperHalfPlane.I = 0 := by simpa [hwI] using hw.2
    rw [hqe, thetaClosedInteriorZeros_ellipticOrbitFiber_eq_single
      f hf delta hkappa htheta hphase hIzero]
    simp [thetaEllipticOrbifoldOrder]
    ring
  · rw [ite_eq_right hqe]
    by_cases hre : w.re = -1
    · rw [
        thetaClosedInteriorZeros_orbitFiber_eq_pair_of_re_eq_neg_one
          f hf hepsilon delta hkappa htheta hphase w hw hre]
      have hne : w ≠ (2 : ℝ) +ᵥ w := by
        intro heq
        have := congrArg (fun z : UpperHalfPlane ↦ z.re) heq
        simp only [UpperHalfPlane.vadd_re, hre] at this
        norm_num at this
      rw [Finset.sum_pair hne]
      have hpRe : ((2 : ℝ) +ᵥ w : UpperHalfPlane).re = 1 := by
        norm_num [UpperHalfPlane.vadd_re, hre]
      rw [thetaClosedRepresentativeWeight_of_re_eq_neg_one w hre,
        thetaClosedRepresentativeWeight_of_re_eq_one _ hpRe]
      have horderw : thetaInteriorOrder f hf w =
          thetaInteriorOrbitOrder f hf hepsilon (thetaInteriorOrbit w) := rfl
      have horderp : thetaInteriorOrder f hf ((2 : ℝ) +ᵥ w) =
          thetaInteriorOrbitOrder f hf hepsilon (thetaInteriorOrbit w) := by
        rw [← thetaInteriorOrbit_two_vadd w]
        rfl
      rw [horderw, horderp]
      ring
    · have hreLeft : -1 < w.re := by
        exact lt_of_le_of_ne (thetaFundamentalDomain_re_bounds hw.1.1).1
          (Ne.symm hre)
      have hreRight : w.re < 1 := hw.1.2.1
      rcases eq_or_lt_of_le hw.1.1.2 with hnorm | hnorm
      · have hreNonpos : w.re ≤ 0 := by
          rcases hw.1.2.2 with hnorm' | hreNonpos
          · linarith
          · exact hreNonpos
        have hreNeg : w.re < 0 := by
          apply lt_of_le_of_ne hreNonpos
          intro hreZero
          have hwI := eq_I_of_norm_eq_one_of_re_eq_zero w hnorm.symm hreZero
          apply hqe
          rw [hwI]
          rfl
        rw [thetaClosedInteriorZeros_orbitFiber_eq_pair_of_unitArc
          f hf delta hkappa htheta hphase w hw hnorm.symm]
        have hne : w ≠ thetaInversion w := by
          intro heq
          have h := congrArg (fun z : UpperHalfPlane ↦ z.re) heq
          rw [thetaOrbitMass_inversion_re_of_unit_norm w hnorm.symm] at h
          linarith
        rw [Finset.sum_pair hne,
          thetaClosedRepresentativeWeight_of_norm_eq_one w hnorm.symm,
          thetaClosedRepresentativeWeight_of_norm_eq_one (thetaInversion w)
            (thetaInversion_preserves_unit_norm hnorm.symm)]
        have horderw : thetaInteriorOrder f hf w =
            thetaInteriorOrbitOrder f hf hepsilon (thetaInteriorOrbit w) := rfl
        have horderp : thetaInteriorOrder f hf (thetaInversion w) =
            thetaInteriorOrbitOrder f hf hepsilon (thetaInteriorOrbit w) := by
          rw [← thetaInteriorOrbit_thetaInversion w]
          rfl
        rw [horderw, horderp]
        ring
      · have hreAbs : |w.re| < 1 := abs_lt.mpr ⟨hreLeft, hreRight⟩
        rw [thetaClosedInteriorZeros_orbitFiber_eq_single_of_strict
          f hf delta hkappa htheta hphase w hw hreAbs hnorm]
        simp only [Finset.sum_singleton]
        rw [thetaClosedRepresentativeWeight_eq_one_of_strict w hreAbs hnorm,
          one_mul]
        rfl

/-- On a genuine upper-half-plane point, the integer used by the generalized argument
principle is the natural analytic multiplicity. -/
@[simp]
theorem thetaArgumentPrincipleOrder_coe
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (z : UpperHalfPlane) :
    thetaArgumentPrincipleOrder f hf (z : ℂ) = thetaInteriorOrder f hf z := by
  simp [thetaArgumentPrincipleOrder, z.im_pos]

/-! ## Removing the auxiliary argument-principle zeros -/

/-- The complex zero set in the closed theta polygon is exactly the coercion-image of its
upper-half-plane version. -/
theorem thetaClosedInteriorZeroSet_eq_coe_image
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) :
    thetaClosedInteriorZeroSet f =
      (fun z : UpperHalfPlane ↦ (z : ℂ)) '' thetaClosedInteriorZeros f := by
  ext z
  constructor
  · intro hz
    let uz : UpperHalfPlane := ⟨z, hz.1⟩
    refine ⟨uz, ?_, rfl⟩
    exact ⟨⟨hz.2.1, hz.2.2.1⟩, hz.2.2.2⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.im_pos, hz.1.1, hz.1.2, by
      simpa only [thetaComplexRescaledFun_coe] using hz.2⟩

/-- A nonzero upper-half-plane point has zero analytic multiplicity in the argument-principle
normalization. -/
theorem thetaArgumentPrincipleOrder_eq_zero_of_ne_zero
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    {z : ℂ} (hz : thetaComplexRescaledFun f z ≠ 0) :
    thetaArgumentPrincipleOrder f hf z = 0 := by
  unfold thetaArgumentPrincipleOrder
  split_ifs with him
  · have hz' : thetaRescaledFun f ⟨z, him⟩ ≠ 0 := by
      rw [← thetaComplexRescaledFun_coe]
      exact hz
    rw [(thetaInteriorOrder_eq_zero_iff f hf ⟨z, him⟩).2 hz']
    simp
  · rfl

namespace ThetaBoundaryArgumentPrincipleData

/-- Every member of the auxiliary finite set which is not a zero in the closed theta polygon
has zero winding-times-order contribution.  This uses the proved exterior winding values on
both sides of the strip and inside the unit circle. -/
theorem winding_mul_order_eq_zero_of_not_mem_closedZero
    {kappa theta : ℝ} {epsilon : ℂ}
    {f : AutomorphicSeries kappa theta epsilon} {hf : f ≠ 0}
    (d : ThetaBoundaryArgumentPrincipleData f hf) {z : ℂ}
    (_hzS : z ∈ d.zeros) (hznot : z ∉ thetaClosedInteriorZeroSet f) :
    windingNumber (thetaBoundary d.B d.H) 0 6 z *
        (thetaArgumentPrincipleOrder f hf z : ℂ) = 0 := by
  by_cases him : 0 < z.im
  · by_cases hzero : thetaComplexRescaledFun f z = 0
    · have houtside : 1 < |z.re| ∨ ‖z‖ < 1 := by
        by_contra hnot
        push Not at hnot
        exact hznot ⟨him, hnot.1, hnot.2, hzero⟩
      rcases houtside with hre | hnorm
      · rcases lt_or_ge z.re 0 with hreNonpos | hreNonneg
        · have hreNeg : z.re < -1 := by
            rw [abs_of_nonpos hreNonpos.le] at hre
            linarith
          have hw := windingNumber_thetaBoundary_eq_zero_of_re_lt_neg_one
              d.hB d.hBH hreNeg
          rw [hw, zero_mul]
        · have hrePos : 1 < z.re := by
            rw [abs_of_nonneg hreNonneg] at hre
            exact hre
          have hw := windingNumber_thetaBoundary_eq_zero_of_one_lt_re
              d.hB d.hBH hrePos
          rw [hw, zero_mul]
      · have hw := windingNumber_thetaBoundary_eq_zero_of_norm_lt_one
            d.hB d.hBH d.hH hnorm
        rw [hw, zero_mul]
    · rw [thetaArgumentPrincipleOrder_eq_zero_of_ne_zero f hf hzero,
        Int.cast_zero, mul_zero]
  · have hord : thetaArgumentPrincipleOrder f hf z = 0 := by
      simp [thetaArgumentPrincipleOrder, him]
    rw [hord, Int.cast_zero, mul_zero]

/-- The generalized argument-principle sum is supported exactly on the genuine closed-polygon
zero set.  The finite set in `d` may contain other zeros in its compact analytic neighbourhood,
but their winding weight is proved to vanish. -/
theorem sum_winding_order_eq_closedInteriorZeroSet
    {kappa theta : ℝ} {epsilon : ℂ}
    {f : AutomorphicSeries kappa theta epsilon} {hf : f ≠ 0}
    (d : ThetaBoundaryArgumentPrincipleData f hf)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    ∑ z ∈ d.zeros,
        windingNumber (thetaBoundary d.B d.H) 0 6 z *
          (thetaArgumentPrincipleOrder f hf z : ℂ) =
      ∑ z ∈ (finite_thetaClosedInteriorZeroSet
          f hf delta hkappa htheta hphase).toFinset,
        windingNumber (thetaBoundary d.B d.H) 0 6 z *
          (thetaArgumentPrincipleOrder f hf z : ℂ) := by
  classical
  symm
  apply Finset.sum_subset
  · intro z hz
    exact d.closedInteriorZero_mem z (by simpa using hz)
  · intro z hzS hznot
    exact d.winding_mul_order_eq_zero_of_not_mem_closedZero hzS (by simpa using hznot)

end ThetaBoundaryArgumentPrincipleData

/-! ## Reindexing the closed divisor by projective orbits -/

/-- Every complex closed-polygon zero has a canonical upper-half-plane lift, and the resulting
orbit belongs to the finite global zero-orbit divisor. -/
def thetaClosedZeroOrbit
    {kappa theta : ℝ} {epsilon : ℂ}
    (_f : AutomorphicSeries kappa theta epsilon) (z : ℂ) : ThetaInteriorOrbit :=
  if hz : 0 < z.im then thetaInteriorOrbit ⟨z, hz⟩ else thetaEllipticOrbit

@[simp]
theorem thetaClosedZeroOrbit_coe
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) :
    thetaClosedZeroOrbit f (z : ℂ) = thetaInteriorOrbit z := by
  simp [thetaClosedZeroOrbit, z.im_pos]

/-- The finite closed zero sum can be regrouped into fibers of the projective orbit map. -/
theorem sum_closedInteriorZeroSet_eq_sum_orbitFibers
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta))
    (F : ℂ → ℂ) :
    ∑ q ∈ (finite_thetaGlobalInteriorZeroOrbits
          f hf delta hkappa htheta hphase).toFinset,
        ∑ z ∈ (finite_thetaClosedInteriorZeroSet
            f hf delta hkappa htheta hphase).toFinset with
          thetaClosedZeroOrbit f z = q, F z =
      ∑ z ∈ (finite_thetaClosedInteriorZeroSet
          f hf delta hkappa htheta hphase).toFinset, F z := by
  classical
  apply Finset.sum_fiberwise_of_maps_to
  intro z hz
  have hzSet : z ∈ thetaClosedInteriorZeroSet f := by simpa using hz
  have him : 0 < z.im := hzSet.1
  have horbit : thetaClosedZeroOrbit f z ∈ thetaGlobalInteriorZeroOrbits f := by
    rw [thetaClosedZeroOrbit, dite_eq_left him]
    have hzU : thetaRescaledFun f ⟨z, him⟩ = 0 := by
      rw [← thetaComplexRescaledFun_coe]
      exact hzSet.2.2.2
    exact ⟨⟨z, him⟩, hzU, rfl⟩
  simpa using horbit

/-- Orbitwise fiber weights determine the whole winding-weighted closed divisor.  This is the
finite reindexing lemma used after the strict, paired-boundary, and elliptic fibers have been
computed geometrically. -/
theorem sum_closedInteriorZeroSet_eq_globalOrbifoldMass_of_fiber
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hepsilon : epsilon ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta))
    (F : ℂ → ℂ)
    (hfiber : ∀ q ∈ thetaGlobalInteriorZeroOrbits f,
      ∑ z ∈ (finite_thetaClosedInteriorZeroSet
          f hf delta hkappa htheta hphase).toFinset with
          thetaClosedZeroOrbit f z = q, F z =
        if q = thetaEllipticOrbit then
          (thetaEllipticOrbifoldOrder f hf : ℂ)
        else (thetaInteriorOrbitOrder f hf hepsilon q : ℂ)) :
    ∑ z ∈ (finite_thetaClosedInteriorZeroSet
        f hf delta hkappa htheta hphase).toFinset, F z =
      (thetaGlobalInteriorOrbifoldMass
        f hf hepsilon delta hkappa htheta hphase : ℂ) := by
  classical
  rw [← sum_closedInteriorZeroSet_eq_sum_orbitFibers
    f hf delta hkappa htheta hphase F]
  unfold thetaGlobalInteriorOrbifoldMass
  push_cast
  apply Finset.sum_congr rfl
  intro q hq
  rw [hfiber q (by simpa using hq)]
  split_ifs <;> rfl

/-! The same regrouping in the upper-half-plane type is more convenient for the geometric
classification of each orbit fiber. -/

theorem sum_thetaClosedInteriorZeros_eq_sum_orbitFibers
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta))
    (F : UpperHalfPlane → ℂ) :
    ∑ q ∈ (finite_thetaGlobalInteriorZeroOrbits
          f hf delta hkappa htheta hphase).toFinset,
        ∑ z ∈ (finite_thetaClosedInteriorZeros
            f hf delta hkappa htheta hphase).toFinset with
          thetaInteriorOrbit z = q, F z =
      ∑ z ∈ (finite_thetaClosedInteriorZeros
          f hf delta hkappa htheta hphase).toFinset, F z := by
  classical
  apply Finset.sum_fiberwise_of_maps_to
  intro z hz
  have hzSet : z ∈ thetaClosedInteriorZeros f := by simpa using hz
  have horbit : thetaInteriorOrbit z ∈ thetaGlobalInteriorZeroOrbits f :=
    ⟨z, hzSet.2, rfl⟩
  simpa using horbit

theorem sum_thetaClosedInteriorZeros_eq_globalOrbifoldMass_of_fiber
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hepsilon : epsilon ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta))
    (F : UpperHalfPlane → ℂ)
    (hfiber : ∀ q ∈ thetaGlobalInteriorZeroOrbits f,
      ∑ z ∈ (finite_thetaClosedInteriorZeros
          f hf delta hkappa htheta hphase).toFinset with
          thetaInteriorOrbit z = q, F z =
        if q = thetaEllipticOrbit then
          (thetaEllipticOrbifoldOrder f hf : ℂ)
        else (thetaInteriorOrbitOrder f hf hepsilon q : ℂ)) :
    ∑ z ∈ (finite_thetaClosedInteriorZeros
        f hf delta hkappa htheta hphase).toFinset, F z =
      (thetaGlobalInteriorOrbifoldMass
        f hf hepsilon delta hkappa htheta hphase : ℂ) := by
  classical
  rw [← sum_thetaClosedInteriorZeros_eq_sum_orbitFibers
    f hf delta hkappa htheta hphase F]
  unfold thetaGlobalInteriorOrbifoldMass
  push_cast
  apply Finset.sum_congr rfl
  intro q hq
  rw [hfiber q (by simpa using hq)]
  split_ifs <;> rfl

/-- Reindex a sum over complex closed-polygon zeros by their unique upper-half-plane lifts. -/
theorem sum_thetaClosedInteriorZeroSet_eq_sum_thetaClosedInteriorZeros
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta))
    (Fℂ : ℂ → ℂ) (Fℍ : UpperHalfPlane → ℂ)
    (hF : ∀ z ∈ thetaClosedInteriorZeros f, Fℂ (z : ℂ) = Fℍ z) :
    ∑ z ∈ (finite_thetaClosedInteriorZeroSet
        f hf delta hkappa htheta hphase).toFinset, Fℂ z =
      ∑ z ∈ (finite_thetaClosedInteriorZeros
        f hf delta hkappa htheta hphase).toFinset, Fℍ z := by
  classical
  symm
  apply Finset.sum_bij
    (s := (finite_thetaClosedInteriorZeros
      f hf delta hkappa htheta hphase).toFinset)
    (t := (finite_thetaClosedInteriorZeroSet
      f hf delta hkappa htheta hphase).toFinset)
    (f := Fℍ) (g := Fℂ) (fun z _hz ↦ (z : ℂ))
  · intro z hz
    have hzSet : z ∈ thetaClosedInteriorZeros f := by simpa using hz
    have : (z : ℂ) ∈ thetaClosedInteriorZeroSet f := by
      rw [thetaClosedInteriorZeroSet_eq_coe_image]
      exact ⟨z, hzSet, rfl⟩
    simpa using this
  · intro z _hz w _hw hzw
    exact UpperHalfPlane.ext hzw
  · intro z hz
    have hzSet : z ∈ thetaClosedInteriorZeroSet f := by simpa using hz
    let uz : UpperHalfPlane := ⟨z, hzSet.1⟩
    have huz : uz ∈ thetaClosedInteriorZeros f := by
      exact ⟨⟨hzSet.2.1, hzSet.2.2.1⟩, by
        rw [← thetaComplexRescaledFun_coe]
        exact hzSet.2.2.2⟩
    exact ⟨uz, ⟨by simpa using huz, rfl⟩⟩
  · intro z hz
    exact (hF z (by simpa using hz)).symm

/-! ## A truncation enclosing the complete divisor -/

/-- Numerical lower bounds on the cusp and ceiling parameters force any admissible theta
boundary to enclose every closed-polygon zero.  This form lets the geometric principal-value
construction and the residue calculation use the very same boundary data. -/
theorem exists_thetaBoundary_enclosingBounds
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    ∃ Bmin Hmin : ℝ,
      ∀ d : ThetaBoundaryArgumentPrincipleData f hf,
        Bmin ≤ d.B → Hmin ≤ d.H →
        ∀ z ∈ thetaClosedInteriorZeros f, d.B⁻¹ < z.im ∧ z.im < d.H := by
  obtain ⟨Y₀, Y₁, hY₀, _hY₁, hconfine⟩ :=
    exists_truncation_containing_thetaClosedInteriorZeroSet
      f hf delta hkappa htheta hphase
  refine ⟨Y₀⁻¹ + 1, Y₁ + 1, ?_⟩
  intro d hdB hdH z hz
  have hzComplex : (z : ℂ) ∈ thetaClosedInteriorZeroSet f :=
    ⟨z.im_pos, hz.1.1, hz.1.2, by
      simpa only [thetaComplexRescaledFun_coe] using hz.2⟩
  have hzTrunc := hconfine hzComplex
  have hdBpos : 0 < d.B := by linarith [d.hB]
  have hBinv : d.B⁻¹ < Y₀ := by
    apply (inv_lt_comm₀ hdBpos hY₀).2
    linarith
  exact ⟨hBinv.trans_le hzTrunc.2.2.1,
    hzTrunc.2.2.2.trans_lt (by linarith)⟩

/-- Choose argument-principle data whose cusp horocycles lie below every closed-polygon zero
and whose ceiling lies above every such zero. -/
theorem exists_thetaBoundaryArgumentPrincipleData_enclosing_closedZeros
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    ∃ d : ThetaBoundaryArgumentPrincipleData f hf,
      ∀ z ∈ thetaClosedInteriorZeros f, d.B⁻¹ < z.im ∧ z.im < d.H := by
  obtain ⟨Bmin, Hmin, henclose⟩ := exists_thetaBoundary_enclosingBounds
    f hf delta hkappa htheta hphase
  obtain ⟨d, hdB, hdH⟩ := exists_thetaBoundaryArgumentPrincipleData_ge
    f hf delta hkappa htheta hphase Bmin Hmin
  exact ⟨d, henclose d hdB hdH⟩

/-- Once the geometric winding number is identified with the explicit representative weight,
the full auxiliary argument-principle sum is the global orbifold divisor mass. -/
theorem ThetaBoundaryArgumentPrincipleData.sum_winding_order_eq_globalOrbifoldMass_of_weights
    {kappa theta : ℝ} {epsilon : ℂ}
    {f : AutomorphicSeries kappa theta epsilon} {hf : f ≠ 0}
    (d : ThetaBoundaryArgumentPrincipleData f hf)
    (hepsilon : epsilon ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta))
    (hweight : ∀ z ∈ thetaClosedInteriorZeros f,
      windingNumber (thetaBoundary d.B d.H) 0 6 (z : ℂ) =
        thetaClosedRepresentativeWeight z) :
    ∑ z ∈ d.zeros,
        windingNumber (thetaBoundary d.B d.H) 0 6 z *
          (thetaArgumentPrincipleOrder f hf z : ℂ) =
      (thetaGlobalInteriorOrbifoldMass
        f hf hepsilon delta hkappa htheta hphase : ℂ) := by
  rw [d.sum_winding_order_eq_closedInteriorZeroSet
    delta hkappa htheta hphase]
  rw [sum_thetaClosedInteriorZeroSet_eq_sum_thetaClosedInteriorZeros
    f hf delta hkappa htheta hphase
    (fun z ↦ windingNumber (thetaBoundary d.B d.H) 0 6 z *
      (thetaArgumentPrincipleOrder f hf z : ℂ))
    (fun z ↦ thetaClosedRepresentativeWeight z *
      (thetaInteriorOrder f hf z : ℂ))]
  · exact sum_thetaClosedRepresentativeWeight_mul_order_eq_globalOrbifoldMass
      f hf hepsilon delta hkappa htheta hphase
  · intro z hz
    rw [hweight z hz, thetaArgumentPrincipleOrder_coe]
    norm_num

/-- Vertical and strict-interior normalization reduce the pointwise winding calculation to the
unit arc alone. -/
theorem ThetaBoundaryArgumentPrincipleData.windingNumber_eq_closedRepresentativeWeight_of_unitArc
    {kappa theta : ℝ} {epsilon : ℂ}
    {f : AutomorphicSeries kappa theta epsilon} {hf : f ≠ 0}
    (d : ThetaBoundaryArgumentPrincipleData f hf)
    (henclose : ∀ z ∈ thetaClosedInteriorZeros f,
      d.B⁻¹ < z.im ∧ z.im < d.H)
    (hunit : ∀ z ∈ thetaClosedInteriorZeros f, ‖(z : ℂ)‖ = 1 →
      windingNumber (thetaBoundary d.B d.H) 0 6 (z : ℂ) = 1 / 2) :
    ∀ z ∈ thetaClosedInteriorZeros f,
      windingNumber (thetaBoundary d.B d.H) 0 6 (z : ℂ) =
        thetaClosedRepresentativeWeight z := by
  intro z hz
  obtain ⟨hbottom, htop⟩ := henclose z hz
  by_cases hleft : z.re = -1
  · rw [windingNumber_thetaBoundary_vertical d.hB d.hBH (Or.inr hleft)
      (one_lt_norm_of_re_eq_neg_one z hleft) hbottom htop,
      thetaClosedRepresentativeWeight_of_re_eq_neg_one z hleft]
  · by_cases hright : z.re = 1
    · rw [windingNumber_thetaBoundary_vertical d.hB d.hBH (Or.inl hright)
        (one_lt_norm_of_re_eq_one z hright) hbottom htop,
        thetaClosedRepresentativeWeight_of_re_eq_one z hright]
    · by_cases hnormEq : ‖(z : ℂ)‖ = 1
      · rw [hunit z hz hnormEq,
          thetaClosedRepresentativeWeight_of_norm_eq_one z hnormEq]
      · have hreBounds := thetaFundamentalDomain_re_bounds hz.1
        have hreLeft : -1 < z.re := lt_of_le_of_ne hreBounds.1 (Ne.symm hleft)
        have hreRight : z.re < 1 := lt_of_le_of_ne hreBounds.2 hright
        have hnorm : 1 < ‖(z : ℂ)‖ :=
          lt_of_le_of_ne hz.1.2 (Ne.symm hnormEq)
        have habs : |z.re| < 1 := abs_lt.mpr ⟨hreLeft, hreRight⟩
        rw [windingNumber_thetaBoundary_eq_one_of_strictInterior
          d.hB d.hBH d.hH hreLeft hreRight hnorm hbottom htop,
          thetaClosedRepresentativeWeight_eq_one_of_strict z habs hnorm]

/-- Every enclosed closed-polygon zero has exactly its orbifold representative weight:
strict representatives have winding one, paired vertical and unit-arc representatives have
winding one half, and the elliptic representative `i` is included in the unit-arc case. -/
theorem ThetaBoundaryArgumentPrincipleData.windingNumber_eq_closedRepresentativeWeight
    {kappa theta : ℝ} {epsilon : ℂ}
    {f : AutomorphicSeries kappa theta epsilon} {hf : f ≠ 0}
    (d : ThetaBoundaryArgumentPrincipleData f hf)
    (henclose : ∀ z ∈ thetaClosedInteriorZeros f,
      d.B⁻¹ < z.im ∧ z.im < d.H) :
    ∀ z ∈ thetaClosedInteriorZeros f,
      windingNumber (thetaBoundary d.B d.H) 0 6 (z : ℂ) =
        thetaClosedRepresentativeWeight z := by
  apply d.windingNumber_eq_closedRepresentativeWeight_of_unitArc henclose
  intro z hz hnorm
  exact windingNumber_thetaBoundary_eq_half_of_norm_eq_one
    d.hB d.hBH d.hH hnorm (henclose z hz).1

/-- Orbitwise pairing plus the already-normalized vertical and strict regions leaves only the
unit-arc half-weight as geometric input. -/
theorem ThetaBoundaryArgumentPrincipleData.sum_winding_order_eq_globalOrbifoldMass_of_unitArc
    {kappa theta : ℝ} {epsilon : ℂ}
    {f : AutomorphicSeries kappa theta epsilon} {hf : f ≠ 0}
    (d : ThetaBoundaryArgumentPrincipleData f hf)
    (hepsilon : epsilon ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta))
    (henclose : ∀ z ∈ thetaClosedInteriorZeros f,
      d.B⁻¹ < z.im ∧ z.im < d.H)
    (hunit : ∀ z ∈ thetaClosedInteriorZeros f, ‖(z : ℂ)‖ = 1 →
      windingNumber (thetaBoundary d.B d.H) 0 6 (z : ℂ) = 1 / 2) :
    ∑ z ∈ d.zeros,
        windingNumber (thetaBoundary d.B d.H) 0 6 z *
          (thetaArgumentPrincipleOrder f hf z : ℂ) =
      (thetaGlobalInteriorOrbifoldMass
        f hf hepsilon delta hkappa htheta hphase : ℂ) :=
  d.sum_winding_order_eq_globalOrbifoldMass_of_weights
    hepsilon delta hkappa htheta hphase
    (d.windingNumber_eq_closedRepresentativeWeight_of_unitArc henclose hunit)

/-- The generalized argument-principle zero sum on any truncation enclosing the complete
closed theta divisor is the global projective interior divisor mass.  All winding weights and
all orbit pairings in this statement are proved rather than supplied as hypotheses. -/
theorem ThetaBoundaryArgumentPrincipleData.sum_winding_order_eq_globalOrbifoldMass
    {kappa theta : ℝ} {epsilon : ℂ}
    {f : AutomorphicSeries kappa theta epsilon} {hf : f ≠ 0}
    (d : ThetaBoundaryArgumentPrincipleData f hf)
    (hepsilon : epsilon ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta))
    (henclose : ∀ z ∈ thetaClosedInteriorZeros f,
      d.B⁻¹ < z.im ∧ z.im < d.H) :
    ∑ z ∈ d.zeros,
        windingNumber (thetaBoundary d.B d.H) 0 6 z *
          (thetaArgumentPrincipleOrder f hf z : ℂ) =
      (thetaGlobalInteriorOrbifoldMass
        f hf hepsilon delta hkappa htheta hphase : ℂ) :=
  d.sum_winding_order_eq_globalOrbifoldMass_of_weights
    hepsilon delta hkappa htheta hphase
    (d.windingNumber_eq_closedRepresentativeWeight henclose)

/-- Expanded form of the exact argument-principle zero sum: every nonelliptic projective orbit
contributes its full order and the elliptic orbit contributes its stabilizer half-order. -/
theorem ThetaBoundaryArgumentPrincipleData.sum_winding_order_eq_elliptic_add_other
    {kappa theta : ℝ} {epsilon : ℂ}
    {f : AutomorphicSeries kappa theta epsilon} {hf : f ≠ 0}
    (d : ThetaBoundaryArgumentPrincipleData f hf)
    (hepsilon : epsilon ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta))
    (henclose : ∀ z ∈ thetaClosedInteriorZeros f,
      d.B⁻¹ < z.im ∧ z.im < d.H) :
    ∑ z ∈ d.zeros,
        windingNumber (thetaBoundary d.B d.H) 0 6 z *
          (thetaArgumentPrincipleOrder f hf z : ℂ) =
      ((thetaEllipticOrbifoldOrder f hf +
        thetaOtherInteriorOrbitMass
          f hf hepsilon delta hkappa htheta hphase : ℝ) : ℂ) := by
  rw [d.sum_winding_order_eq_globalOrbifoldMass
    hepsilon delta hkappa htheta hphase henclose,
    thetaGlobalInteriorOrbifoldMass_eq]

/-- There exists a complete argument-principle truncation whose weighted zero sum is already
the expanded elliptic-plus-other-orbits mass.  The stronger arbitrary-truncation theorem above
is used when this boundary must also carry a separately constructed geometric principal value. -/
theorem exists_thetaBoundaryArgumentPrincipleData_sum_winding_order_eq_elliptic_add_other
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hepsilon : epsilon ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    ∃ d : ThetaBoundaryArgumentPrincipleData f hf,
      ∑ z ∈ d.zeros,
          windingNumber (thetaBoundary d.B d.H) 0 6 z *
            (thetaArgumentPrincipleOrder f hf z : ℂ) =
        ((thetaEllipticOrbifoldOrder f hf +
          thetaOtherInteriorOrbitMass
            f hf hepsilon delta hkappa htheta hphase : ℝ) : ℂ) := by
  obtain ⟨d, henclose⟩ :=
    exists_thetaBoundaryArgumentPrincipleData_enclosing_closedZeros
      f hf delta hkappa htheta hphase
  exact ⟨d, d.sum_winding_order_eq_elliptic_add_other
    hepsilon delta hkappa htheta hphase henclose⟩

end

end MeyerProblem.Appendix
