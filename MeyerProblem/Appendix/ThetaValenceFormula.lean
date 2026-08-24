import MeyerProblem.Appendix.ThetaOrbitMass
import MeyerProblem.Appendix.ThetaPVAssembly
import TauCeti.Analysis.Contour.Argument.CyclePV
import TauCeti.Analysis.Contour.Cauchy.PrincipalValue.On

/-!
# The independent theta valence formula

This module contains the final assembly of the optional appendix.  The elementary multiplier
lemmas below are independent of the contour calculation; the global valence theorem and its
unconditional consequences are added after the contour argument-principle modules.
-/

namespace MeyerProblem.Appendix

noncomputable section

open Complex

namespace ThetaBoundaryArgumentPrincipleData

/-- Apply Tau Ceti's boundary-tolerant argument principle to the complete finite zero package
carried by `d`.  Zeros on the contour are counted by generalized winding numbers. -/
theorem hasCauchyPV_logDeriv
    {kappa theta : ℝ} {epsilon : ℂ}
    {f : AutomorphicSeries kappa theta epsilon} {hf : f ≠ 0}
    (d : ThetaBoundaryArgumentPrincipleData f hf) :
    TauCeti.Contour.HasCauchyPV (thetaBoundary d.B d.H) 0 6
      (logDeriv (thetaComplexRescaledFun f))
      (2 * (Real.pi : ℂ) * Complex.I *
        ∑ z ∈ d.zeros,
          TauCeti.Contour.windingNumber (thetaBoundary d.B d.H) 0 6 z *
            (thetaArgumentPrincipleOrder f hf z : ℂ)) :=
  TauCeti.Contour.hasCauchyPV_logDeriv_nullHomologous
    d.isOpen_U d.offZeros d.meromorphicAt d.order_eq d.immersion
    d.boundary_mem_U d.closed d.base_not_mem d.nullHomologous

/-- Repackage the argument-principle value after the winding-weighted finite zero sum has been
identified with the orbifold elliptic order plus the remaining projective-orbit mass. -/
theorem hasCauchyPV_residueMass
    {kappa theta : ℝ} {epsilon : ℂ}
    {f : AutomorphicSeries kappa theta epsilon} {hf : f ≠ 0}
    (d : ThetaBoundaryArgumentPrincipleData f hf) (otherInteriorMass : ℝ)
    (hsum :
      ∑ z ∈ d.zeros,
          TauCeti.Contour.windingNumber (thetaBoundary d.B d.H) 0 6 z *
            (thetaArgumentPrincipleOrder f hf z : ℂ) =
        ((thetaEllipticOrbifoldOrder f hf + otherInteriorMass : ℝ) : ℂ)) :
    TauCeti.Contour.HasCauchyPV (thetaBoundary d.B d.H) 0 6
      (logDeriv (thetaComplexRescaledFun f))
      (2 * (Real.pi : ℂ) * Complex.I *
        ((thetaEllipticOrbifoldOrder f hf + otherInteriorMass : ℝ) : ℂ)) := by
  simpa only [hsum] using d.hasCauchyPV_logDeriv

end ThetaBoundaryArgumentPrincipleData

/-- A complex number whose square is one is one of the two signs. -/
theorem eq_one_or_eq_neg_one_of_sq_eq_one {epsilon : ℂ} (h : epsilon ^ 2 = 1) :
    epsilon = 1 ∨ epsilon = -1 := by
  have hfactor : (epsilon - 1) * (epsilon + 1) = 0 := by
    calc
      (epsilon - 1) * (epsilon + 1) = epsilon ^ 2 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr h
  rcases mul_eq_zero.mp hfactor with hleft | hright
  · exact Or.inl (sub_eq_zero.mp hleft)
  · exact Or.inr (eq_neg_of_add_eq_zero_left hright)

/-- Every sign has a real phase representative in the normalization used at the cusp `1`. -/
theorem exists_phase_of_sq_eq_one {epsilon : ℂ} (h : epsilon ^ 2 = 1) :
    ∃ delta : ℝ,
      epsilon = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta) := by
  rcases eq_one_or_eq_neg_one_of_sq_eq_one h with rfl | rfl
  · exact ⟨0, by simp⟩
  · refine ⟨1 / 2, ?_⟩
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) =
      (Real.pi : ℂ) * Complex.I by norm_num; ring]
    exact Complex.exp_pi_mul_I.symm

/-- A nonzero automorphic series supplies its own cusp-one phase representative. -/
theorem AutomorphicSeries.exists_phase_of_ne_zero
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) :
    ∃ delta : ℝ,
      epsilon = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta) :=
  exists_phase_of_sq_eq_one (AutomorphicSeries.epsilon_sq_eq_one_of_ne_zero f hf)

/-- The final normalization calculation for the theta contour.  Equality of the residue-side
principal value and the geometrically evaluated principal value is equivalent to the real
valence sum with curvature budget `κ / 4`. -/
theorem thetaValenceSum_eq_of_principalValue_eq
    {interior infinity cuspOne kappa : ℝ}
    (h : 2 * (Real.pi : ℂ) * Complex.I * (interior : ℂ) =
      -2 * (Real.pi : ℂ) * Complex.I * ((infinity + cuspOne : ℝ) : ℂ) +
        (Real.pi : ℂ) * Complex.I * (kappa : ℂ) / 2) :
    infinity + cuspOne + interior = kappa / 4 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hpi) hI
  have hcomplex :
      ((infinity + cuspOne + interior : ℝ) : ℂ) = (kappa / 4 : ℝ) := by
    apply (mul_left_cancel₀ hc)
    calc
      2 * (Real.pi : ℂ) * Complex.I * ((infinity + cuspOne + interior : ℝ) : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * ((infinity + cuspOne : ℝ) : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I * (interior : ℂ) := by
        push_cast
        ring
      _ = 2 * (Real.pi : ℂ) * Complex.I * ((infinity + cuspOne : ℝ) : ℂ) +
          (-2 * (Real.pi : ℂ) * Complex.I * ((infinity + cuspOne : ℝ) : ℂ) +
            (Real.pi : ℂ) * Complex.I * (kappa : ℂ) / 2) := by rw [h]
      _ = 2 * (Real.pi : ℂ) * Complex.I * ((kappa / 4 : ℝ) : ℂ) := by
        push_cast
        field_simp
        ring
  exact_mod_cast hcomplex

/-- The abstract final assembly: the argument-principle principal value and the geometric
principal value may use different excision sets, because Tau Ceti proves uniqueness for the
intrinsic `HasCauchyPV` predicate. -/
theorem thetaActualValenceSum_eq_of_principalValues
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta otherInteriorMass : ℝ) {gamma : ℝ → ℂ} {a b : ℝ} {G : ℂ → ℂ}
    (hresidue : TauCeti.Contour.HasCauchyPV gamma a b G
      (2 * (Real.pi : ℂ) * Complex.I *
        ((thetaEllipticOrbifoldOrder f hf + otherInteriorMass : ℝ) : ℂ)))
    (hgeometric : TauCeti.Contour.HasCauchyPV gamma a b G
      (-2 * (Real.pi : ℂ) * Complex.I *
          ((thetaInfinityOrder f hf + thetaCuspOneOrder f delta : ℝ) : ℂ) +
        (Real.pi : ℂ) * Complex.I * (kappa : ℂ) / 2)) :
    thetaActualValenceSum f hf delta otherInteriorMass = kappa / 4 := by
  have hpv := hresidue.unique hgeometric
  have hsum := thetaValenceSum_eq_of_principalValue_eq
    (interior := thetaEllipticOrbifoldOrder f hf + otherInteriorMass)
    (infinity := thetaInfinityOrder f hf)
    (cuspOne := thetaCuspOneOrder f delta) hpv
  simpa only [thetaActualValenceSum, add_assoc] using hsum

/-- Assemble the two principal-value evaluations carried by one theta-boundary truncation.
The first hypothesis is the exact winding-weighted orbit mass; the second is the independent
geometric evaluation of the same logarithmic-derivative contour. -/
theorem thetaActualValenceSum_eq_of_boundaryData
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta otherInteriorMass : ℝ)
    (d : ThetaBoundaryArgumentPrincipleData f hf)
    (hsum :
      ∑ z ∈ d.zeros,
          TauCeti.Contour.windingNumber (thetaBoundary d.B d.H) 0 6 z *
            (thetaArgumentPrincipleOrder f hf z : ℂ) =
        ((thetaEllipticOrbifoldOrder f hf + otherInteriorMass : ℝ) : ℂ))
    (hgeometric : TauCeti.Contour.HasCauchyPV
      (thetaBoundary d.B d.H) 0 6 (logDeriv (thetaComplexRescaledFun f))
      (-2 * Real.pi * Complex.I *
          ((thetaInfinityOrder f hf : ℂ) + (thetaCuspOneOrder f delta : ℂ)) +
        (Real.pi : ℂ) * Complex.I * (kappa : ℂ) / 2)) :
    thetaActualValenceSum f hf delta otherInteriorMass = kappa / 4 := by
  apply thetaActualValenceSum_eq_of_principalValues f hf delta otherInteriorMass
    (d.hasCauchyPV_residueMass otherInteriorMass hsum)
  simpa only [ofReal_add] using hgeometric

/-- **Independent theta-group valence formula.**  The two cusp orders, the elliptic half-order,
and every other projective interior-orbit order exhaust the curvature budget `κ / 4`.

The proof chooses one truncation large enough both to enclose the complete divisor and to support
the synchronized geometric principal value.  Tau Ceti's generalized argument principle evaluates
that same contour by its winding-weighted residues, so uniqueness of `HasCauchyPV` gives the
displayed real identity. -/
theorem thetaValenceFormula
    {kappa theta delta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hphase : epsilon = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    thetaInfinityOrder f hf + thetaCuspOneOrder f delta +
        thetaEllipticOrbifoldOrder f hf +
        thetaOtherInteriorOrbitMass f hf
          (hphase.symm ▸ Complex.exp_ne_zero _) delta hkappa htheta hphase =
      kappa / 4 := by
  have hepsilon : epsilon ≠ 0 := hphase.symm ▸ Complex.exp_ne_zero _
  obtain ⟨Bmin, Hmin, henclose⟩ :=
    exists_thetaBoundary_enclosingBounds f hf delta hkappa htheta hphase
  obtain ⟨d, hdB, hdH, S, hgeometricWith⟩ :=
    exists_thetaBoundaryArgumentPrincipleData_hasCauchyPVWith_logDeriv_eq_orders_ge
      f hf hkappa htheta hphase Bmin Hmin
  have hsum := d.sum_winding_order_eq_elliptic_add_other
    hepsilon delta hkappa htheta hphase (henclose d hdB hdH)
  have hval := thetaActualValenceSum_eq_of_boundaryData f hf delta
    (thetaOtherInteriorOrbitMass f hf hepsilon delta hkappa htheta hphase)
    d hsum hgeometricWith.hasCauchyPV
  simpa only [thetaActualValenceSum] using hval

/-- Turn the geometric valence-sum identity into the appendix's arithmetic certificate, retaining
the actual cusp-one and interior orders rather than introducing abstract witnesses. -/
theorem hasThetaValenceEquality_of_actualValenceSum_eq
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta otherInteriorMass : ℝ) (hother : 0 ≤ otherInteriorMass)
    (hval : thetaActualValenceSum f hf delta otherInteriorMass = kappa / 4) :
    HasThetaValenceEquality f hf := by
  refine ⟨thetaCuspOneOrder f delta,
    (thetaInteriorOrder f hf UpperHalfPlane.I : ℝ), otherInteriorMass,
    thetaCuspOneOrder_nonneg f delta, ?_, hother, ?_⟩
  · exact_mod_cast Nat.zero_le (thetaInteriorOrder f hf UpperHalfPlane.I)
  · exact (thetaValenceEquality_iff_actualValenceSum_eq
      f hf delta otherInteriorMass).2 hval

/-- Negative sign strengthens the actual elliptic order in the geometric valence identity from
nonnegative to at least one, yielding the negative-sign certificate used by the vanishing proof. -/
theorem hasNegativeThetaValenceEquality_of_actualValenceSum_eq
    {kappa theta : ℝ}
    (f : AutomorphicSeries kappa theta (-1 : ℂ)) (hf : f ≠ 0)
    (delta otherInteriorMass : ℝ) (hother : 0 ≤ otherInteriorMass)
    (hval : thetaActualValenceSum f hf delta otherInteriorMass = kappa / 4) :
    HasNegativeThetaValenceEquality f hf := by
  refine ⟨thetaCuspOneOrder f delta,
    (thetaInteriorOrder f hf UpperHalfPlane.I : ℝ), otherInteriorMass,
    thetaCuspOneOrder_nonneg f delta, ?_, hother, ?_⟩
  · exact_mod_cast one_le_thetaInteriorOrder_I_of_negative f hf
  · exact (thetaValenceEquality_iff_actualValenceSum_eq
      f hf delta otherInteriorMass).2 hval

/-- Every nonzero theta automorphic series satisfies the exact valence certificate.  This is the
public certificate-form corollary of `thetaValenceFormula`; its phase is supplied intrinsically
by the nonzero series. -/
theorem hasThetaValenceEquality
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta) :
    HasThetaValenceEquality f hf := by
  obtain ⟨delta, hphase⟩ := AutomorphicSeries.exists_phase_of_ne_zero f hf
  let hepsilon : epsilon ≠ 0 := hphase.symm ▸ Complex.exp_ne_zero _
  let otherInteriorMass : ℝ :=
    thetaOtherInteriorOrbitMass f hf hepsilon delta hkappa htheta hphase
  apply hasThetaValenceEquality_of_actualValenceSum_eq
    f hf delta otherInteriorMass
  · exact thetaOtherInteriorOrbitMass_nonneg
      f hf hepsilon delta hkappa htheta hphase
  · have hformula := thetaValenceFormula f hf hkappa htheta hphase
    simpa only [thetaActualValenceSum, otherInteriorMass, hepsilon] using hformula

/-- Every nonzero negative-sign theta automorphic series satisfies the strengthened exact
valence certificate, including the forced elliptic order at least one. -/
theorem hasNegativeThetaValenceEquality
    {kappa theta : ℝ}
    (f : AutomorphicSeries kappa theta (-1 : ℂ)) (hf : f ≠ 0)
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta) :
    HasNegativeThetaValenceEquality f hf := by
  obtain ⟨delta, hphase⟩ := AutomorphicSeries.exists_phase_of_ne_zero f hf
  let hepsilon : (-1 : ℂ) ≠ 0 := hphase.symm ▸ Complex.exp_ne_zero _
  let otherInteriorMass : ℝ :=
    thetaOtherInteriorOrbitMass f hf hepsilon delta hkappa htheta hphase
  apply hasNegativeThetaValenceEquality_of_actualValenceSum_eq
    f hf delta otherInteriorMass
  · exact thetaOtherInteriorOrbitMass_nonneg
      f hf hepsilon delta hkappa htheta hphase
  · have hformula := thetaValenceFormula f hf hkappa htheta hphase
    simpa only [thetaActualValenceSum, otherInteriorMass, hepsilon] using hformula

/-- Independent appendix proof that the negative-sign automorphic-series space vanishes in the
paper's range.  It uses only the global theta valence formula proved in this appendix. -/
theorem negativeAutomorphicSeries_eq_zero
    {kappa theta : ℝ} (hkappa0 : 0 ≤ kappa)
    (htheta : 0 < theta) (hkappa : kappa ≤ 3 / 2)
    (f : AutomorphicSeries kappa theta (-1 : ℂ)) :
    f = 0 :=
  negativeAutomorphicSeries_eq_zero_of_valence htheta hkappa
    (fun g hg ↦ hasNegativeThetaValenceEquality g hg hkappa0 htheta.le) f

/-- Dimension-zero form of the independent negative-sign vanishing theorem. -/
theorem finrank_negativeAutomorphicSeries_eq_zero
    {kappa theta : ℝ} (hkappa0 : 0 ≤ kappa)
    (htheta : 0 < theta) (hkappa : kappa ≤ 3 / 2) :
    Module.finrank ℂ (AutomorphicSeries kappa theta (-1 : ℂ)) = 0 :=
  finrank_negativeAutomorphicSeries_eq_zero_of_valence htheta hkappa
    (fun f hf ↦ hasNegativeThetaValenceEquality f hf hkappa0 htheta.le)

/-- Independent appendix proof that every fixed-sign automorphic-series space has dimension at
most one whenever `kappa / 4 < theta + 1`. -/
theorem finrank_automorphicSeries_le_one
    {kappa theta : ℝ} {epsilon : ℂ}
    (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hrange : kappa / 4 < theta + 1) :
    Module.finrank ℂ (AutomorphicSeries kappa theta epsilon) ≤ 1 :=
  finrank_automorphicSeries_le_one_of_uniform_valence hrange
    (fun f hf ↦ hasThetaValenceEquality f hf hkappa htheta)

end

end MeyerProblem.Appendix
