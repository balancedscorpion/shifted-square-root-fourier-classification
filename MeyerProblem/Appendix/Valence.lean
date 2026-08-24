import MeyerProblem.Appendix.ThetaGroup

/-!
# Independent theta-group valence interface

This file records the parts of Appendix A of the paper that can be proved directly from the
coefficient-level automorphic-series API, independently of the quotient-rigidity classification.
It rescales a level-four Fricke series to the theta variable, proves its two generator laws and
the resulting Petersson-norm invariance, and proves the forced zero at the elliptic fixed point
for the negative sign.

The final Green-formula step is isolated as the exact numerical valence equality it produces.
The consequences below use every term of that equality with its geometric nonnegativity; they
do not import the principal classification theorem.  Establishing the equality itself requires
a compactified theta-group quotient, cusp orders, orbifold zero orders, and Green's formula on
a truncated and punctured fundamental domain.  Those APIs are not currently supplied by the
pinned mathlib revision.
-/

namespace MeyerProblem.Appendix

noncomputable section

open Complex Set
open scoped MatrixGroups UpperHalfPlane

/-! ## Petersson norm -/

/-- The real-weight Petersson norm of the rescaled series. -/
def thetaPeterssonNorm {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) : ℝ :=
  z.im ^ (kappa / 2) * ‖thetaRescaledFun f z‖

/-- The translation multiplier in equation (96) is unitary. -/
theorem norm_thetaTranslationMultiplier (theta : ℝ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * theta)‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

/-- Petersson norm invariance under the theta translation `T²`. -/
theorem thetaPeterssonNorm_translate_two {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) :
    thetaPeterssonNorm f ((2 : ℝ) +ᵥ z) = thetaPeterssonNorm f z := by
  rw [thetaPeterssonNorm, thetaPeterssonNorm, thetaRescaledFun_translate_two,
    norm_mul, norm_thetaTranslationMultiplier]
  simp

/-- The theta-inversion automorphy factor has norm `‖Z‖^κ`. -/
theorem norm_thetaInversionFactor (z : UpperHalfPlane) (kappa : ℝ) :
    ‖rightHalfPower (-Complex.I * (z : ℂ)) kappa‖ = ‖(z : ℂ)‖ ^ kappa := by
  have hmem : -Complex.I * (z : ℂ) ∈ rightHalfPlaneSet := by
    rw [mem_rightHalfPlaneSet_iff]
    simp [Complex.mul_re]
    exact z.im_pos
  rw [norm_rightHalfPower hmem]
  congr 1
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul]

/-- Petersson norm invariance under theta inversion for a unitary Fricke sign. -/
theorem thetaPeterssonNorm_inversion {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hepsilon : ‖epsilon‖ = 1)
    (z : UpperHalfPlane) :
    thetaPeterssonNorm f (thetaInversion z) = thetaPeterssonNorm f z := by
  rw [thetaPeterssonNorm, thetaPeterssonNorm, thetaRescaledFun_inversion,
    norm_mul, norm_mul, hepsilon, one_mul, norm_thetaInversionFactor,
    thetaInversion_im]
  have hy : 0 < z.im := z.im_pos
  have hn : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.ne_zero
  have hnormpow : Complex.normSq (z : ℂ) ^ (kappa / 2) = ‖(z : ℂ)‖ ^ kappa := by
    rw [← Complex.sq_norm, ← Real.rpow_two, ← Real.rpow_mul hn.le]
    congr 1
    ring
  rw [Real.div_rpow hy.le (Complex.normSq_nonneg z), hnormpow]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hn kappa)]

/-- Petersson norm invariance under the actual matrix action of the theta generator `T²`. -/
theorem thetaPeterssonNorm_T_sq {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) :
    thetaPeterssonNorm f (Modular.T ^ 2 • z) = thetaPeterssonNorm f z := by
  rw [T_sq_smul]
  exact thetaPeterssonNorm_translate_two f z

/-- Petersson norm invariance under the actual matrix action of `S`, for a unitary sign. -/
theorem thetaPeterssonNorm_S {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hepsilon : ‖epsilon‖ = 1)
    (z : UpperHalfPlane) :
    thetaPeterssonNorm f (ModularGroup.S • z) = thetaPeterssonNorm f z := by
  rw [← thetaInversion_eq_S_smul]
  exact thetaPeterssonNorm_inversion f hepsilon z

/-- The Petersson norm is invariant under every element of the concrete theta subgroup
`closure {S,T²}`.  This is proved from the two generator calculations, including inverse and
product closure, rather than postulated as a bundled automorphy assumption. -/
theorem thetaPeterssonNorm_ThetaGroup {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hepsilon : ‖epsilon‖ = 1)
    (gamma : SL(2, ℤ)) (hgamma : gamma ∈ ThetaGroup) (z : UpperHalfPlane) :
    thetaPeterssonNorm f (gamma • z) = thetaPeterssonNorm f z := by
  change gamma ∈ Subgroup.closure thetaGenerators at hgamma
  revert z
  refine Subgroup.closure_induction (p := fun gamma _ ↦ ∀ z : UpperHalfPlane,
    thetaPeterssonNorm f (gamma • z) = thetaPeterssonNorm f z) ?_ ?_ ?_ ?_ hgamma
  · intro x hx z
    simp only [thetaGenerators, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact thetaPeterssonNorm_S f hepsilon z
    · exact thetaPeterssonNorm_T_sq f z
  · intro z
    simp
  · intro x y hx hy hxinv hyinv z
    rw [mul_smul, hxinv, hyinv]
  · intro x hx hxinv z
    have h := hxinv (x⁻¹ • z)
    rw [← mul_smul, mul_inv_cancel x, one_smul] at h
    exact h.symm

/-! ## The elliptic fixed point -/

@[simp]
theorem thetaInversion_I : thetaInversion UpperHalfPlane.I = UpperHalfPlane.I := by
  apply UpperHalfPlane.ext
  simp [thetaInversion]

/-- At the elliptic fixed point the right-half-plane power is exactly one, for every real
weight. -/
@[simp]
theorem thetaInversionFactor_I (kappa : ℝ) :
    rightHalfPower (-Complex.I * (UpperHalfPlane.I : ℂ)) kappa = 1 := by
  have hfactor : -Complex.I * (UpperHalfPlane.I : ℂ) = 1 := by
    norm_num [UpperHalfPlane.I]
  rw [hfactor]
  unfold rightHalfPower LogR
  rw [Complex.log_one]
  simp

/-- A rescaled series with negative Fricke sign vanishes at the elliptic fixed point `i`.
This is the concrete fixed-point argument in the last paragraph of Appendix A. -/
theorem thetaRescaledFun_I_eq_zero_of_negative
    {kappa theta : ℝ} (f : AutomorphicSeries kappa theta (-1 : ℂ)) :
    thetaRescaledFun f UpperHalfPlane.I = 0 := by
  have h := thetaRescaledFun_inversion f UpperHalfPlane.I
  simp only [thetaInversion_I, thetaInversionFactor_I] at h
  have hs : thetaRescaledFun f UpperHalfPlane.I =
      (-1 : ℂ) * thetaRescaledFun f UpperHalfPlane.I := by
    simpa using h
  have htwo : (2 : ℂ) * thetaRescaledFun f UpperHalfPlane.I = 0 := by
    calc
      (2 : ℂ) * thetaRescaledFun f UpperHalfPlane.I =
          thetaRescaledFun f UpperHalfPlane.I -
            (-1 : ℂ) * thetaRescaledFun f UpperHalfPlane.I := by ring
      _ = 0 := sub_eq_zero.mpr hs
  exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

/-! ## Exact valence equality and arithmetic consequences -/

/-- The numerical content of the theta-group valence formula (105).  The cusp-one order,
elliptic order, and the sum of all remaining interior orders are kept separate so that their
individual geometric nonnegativity remains visible. -/
def ThetaValenceEquality (kappa theta : ℝ) (m : ℕ)
    (cuspOne ellipticOrder otherOrders : ℝ) : Prop :=
  theta + m + cuspOne + ellipticOrder / 2 + otherOrders = kappa / 4

/-- Dropping the nonnegative divisor terms from the exact valence equality gives the basic
threshold inequality `θ + m ≤ κ/4`. -/
theorem theta_add_index_le_of_valence
    {kappa theta cuspOne ellipticOrder otherOrders : ℝ} {m : ℕ}
    (hval : ThetaValenceEquality kappa theta m cuspOne ellipticOrder otherOrders)
    (hcusp : 0 ≤ cuspOne) (helliptic : 0 ≤ ellipticOrder)
    (hother : 0 ≤ otherOrders) :
    theta + m ≤ kappa / 4 := by
  unfold ThetaValenceEquality at hval
  nlinarith

/-- For weight `1/2`, a nonzero form satisfying the valence equality obeys `θ ≤ 1/8`. -/
theorem theta_le_one_eighth_of_valence
    {theta cuspOne ellipticOrder otherOrders : ℝ} {m : ℕ}
    (hval : ThetaValenceEquality (1 / 2) theta m cuspOne ellipticOrder otherOrders)
    (hcusp : 0 ≤ cuspOne) (helliptic : 0 ≤ ellipticOrder)
    (hother : 0 ≤ otherOrders) :
    theta ≤ 1 / 8 := by
  have h := theta_add_index_le_of_valence hval hcusp helliptic hother
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  norm_num at h ⊢
  linarith

/-- For weight `3/2`, a nonzero form satisfying the valence equality obeys `θ ≤ 3/8`. -/
theorem theta_le_three_eighths_of_valence
    {theta cuspOne ellipticOrder otherOrders : ℝ} {m : ℕ}
    (hval : ThetaValenceEquality (3 / 2) theta m cuspOne ellipticOrder otherOrders)
    (hcusp : 0 ≤ cuspOne) (helliptic : 0 ≤ ellipticOrder)
    (hother : 0 ≤ otherOrders) :
    theta ≤ 3 / 8 := by
  have h := theta_add_index_le_of_valence hval hcusp helliptic hother
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  norm_num at h ⊢
  linarith

/-- Once `θ > 0` and `κ ≤ 3/2`, the forced elliptic zero of a negative-sign form is
incompatible with the exact valence equality. -/
theorem no_negative_sign_valence
    {kappa theta cuspOne ellipticOrder otherOrders : ℝ} {m : ℕ}
    (htheta : 0 < theta) (hkappa : kappa ≤ 3 / 2)
    (hval : ThetaValenceEquality kappa theta m cuspOne ellipticOrder otherOrders)
    (hcusp : 0 ≤ cuspOne) (helliptic : 1 ≤ ellipticOrder)
    (hother : 0 ≤ otherOrders) : False := by
  unfold ThetaValenceEquality at hval
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

/-- If the leading coefficient is cancelled, then the valence equality forces the impossible
inequality `θ + 1 ≤ κ/4` whenever `κ/4 < θ+1`.  This is the arithmetic engine behind
the appendix's at-most-one-dimensionality argument. -/
theorem no_cancelled_leading_coefficient_valence
    {kappa theta cuspOne ellipticOrder otherOrders : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hrange : kappa / 4 < theta + 1)
    (hval : ThetaValenceEquality kappa theta m cuspOne ellipticOrder otherOrders)
    (hcusp : 0 ≤ cuspOne) (helliptic : 0 ≤ ellipticOrder)
    (hother : 0 ≤ otherOrders) : False := by
  have hbound := theta_add_index_le_of_valence hval hcusp helliptic hother
  have hmreal : (1 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith

/-! ### The coefficient-cancellation dimension argument -/

/-- A nonzero coefficient-level automorphic series has a first nonzero coefficient. -/
theorem exists_coeff_ne_zero_of_ne_zero
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) :
    ∃ n : ℕ, AutomorphicSeries.coeff f n ≠ 0 := by
  by_contra h
  push Not at h
  apply hf
  apply AutomorphicSeries.ext
  intro n
  simpa using h n

/-- The least exponent index in the shifted Fourier expansion of a nonzero automorphic series. -/
def firstNonzeroIndex
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) : ℕ :=
  Nat.find (exists_coeff_ne_zero_of_ne_zero f hf)

/-- The coefficient at `firstNonzeroIndex` is nonzero. -/
theorem coeff_firstNonzeroIndex_ne_zero
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) :
    AutomorphicSeries.coeff f (firstNonzeroIndex f hf) ≠ 0 :=
  Nat.find_spec (exists_coeff_ne_zero_of_ne_zero f hf)

/-- Cancelling coefficient zero forces the first nonzero exponent index to be at least one. -/
theorem one_le_firstNonzeroIndex_of_coeff_zero
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hzero : AutomorphicSeries.coeff f 0 = 0) :
    1 ≤ firstNonzeroIndex f hf := by
  rw [Nat.one_le_iff_ne_zero]
  intro hindex
  have hcoeff := coeff_firstNonzeroIndex_ne_zero f hf
  rw [hindex] at hcoeff
  exact hcoeff hzero

/-- The exact valence data attached to one nonzero form.  This is deliberately a predicate on
the *equality* (105), rather than an assumed upper bound, so downstream threshold arguments can
be audited against the paper term by term. -/
def HasThetaValenceEquality
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) : Prop :=
  ∃ cuspOne ellipticOrder otherOrders : ℝ,
    0 ≤ cuspOne ∧ 0 ≤ ellipticOrder ∧ 0 ≤ otherOrders ∧
      ThetaValenceEquality kappa theta (firstNonzeroIndex f hf)
        cuspOne ellipticOrder otherOrders

/-- Exact valence data for a nonzero negative-sign form, including the lower bound one on its
elliptic order forced by its zero at `i`.  `ThetaValenceFormula` constructs this certificate
unconditionally from the compactified divisor and global contour argument. -/
def HasNegativeThetaValenceEquality
    {kappa theta : ℝ}
    (f : AutomorphicSeries kappa theta (-1 : ℂ)) (hf : f ≠ 0) : Prop :=
  ∃ cuspOne ellipticOrder otherOrders : ℝ,
    0 ≤ cuspOne ∧ 1 ≤ ellipticOrder ∧ 0 ≤ otherOrders ∧
      ThetaValenceEquality kappa theta (firstNonzeroIndex f hf)
        cuspOne ellipticOrder otherOrders

/-- The negative-sign automorphic-series space vanishes once each hypothetical nonzero form is
supplied with the exact valence equality and the elliptic order forced at `i`. -/
theorem negativeAutomorphicSeries_eq_zero_of_valence
    {kappa theta : ℝ} (htheta : 0 < theta) (hkappa : kappa ≤ 3 / 2)
    (hval : ∀ (f : AutomorphicSeries kappa theta (-1 : ℂ)) (hf : f ≠ 0),
      HasNegativeThetaValenceEquality f hf)
    (f : AutomorphicSeries kappa theta (-1 : ℂ)) :
    f = 0 := by
  by_contra hf
  obtain ⟨cuspOne, ellipticOrder, otherOrders, hcusp, helliptic, hother, heq⟩ :=
    hval f hf
  exact no_negative_sign_valence htheta hkappa heq hcusp helliptic hother

/-- Dimension-zero form of the conditional negative-sign valence conclusion. -/
theorem finrank_negativeAutomorphicSeries_eq_zero_of_valence
    {kappa theta : ℝ} (htheta : 0 < theta) (hkappa : kappa ≤ 3 / 2)
    (hval : ∀ (f : AutomorphicSeries kappa theta (-1 : ℂ)) (hf : f ≠ 0),
      HasNegativeThetaValenceEquality f hf) :
    Module.finrank ℂ (AutomorphicSeries kappa theta (-1 : ℂ)) = 0 := by
  let _ : Subsingleton (AutomorphicSeries kappa theta (-1 : ℂ)) :=
    ⟨fun f g ↦ by
      rw [negativeAutomorphicSeries_eq_zero_of_valence htheta hkappa hval f,
        negativeAutomorphicSeries_eq_zero_of_valence htheta hkappa hval g]⟩
  exact Module.finrank_zero_of_subsingleton

/-- In the range `κ/4 < θ+1`, exact valence data forces coefficient zero of every nonzero
form to be nonzero. -/
theorem coeff_zero_ne_zero_of_valence
    {kappa theta : ℝ} {epsilon : ℂ}
    (hrange : kappa / 4 < theta + 1)
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (hval : HasThetaValenceEquality f hf) :
    AutomorphicSeries.coeff f 0 ≠ 0 := by
  intro hzero
  obtain ⟨cuspOne, ellipticOrder, otherOrders, hcusp, helliptic, hother, heq⟩ := hval
  exact no_cancelled_leading_coefficient_valence
    (one_le_firstNonzeroIndex_of_coeff_zero f hf hzero) hrange heq
    hcusp helliptic hother

/-- Conditional on the exact theta-group valence equality for every nonzero form, every form is
a scalar multiple of any fixed nonzero form.  This is the coefficient-cancellation proof of the
appendix's at-most-one-dimensionality statement. -/
theorem eq_smul_of_uniform_valence
    {kappa theta : ℝ} {epsilon : ℂ}
    (hrange : kappa / 4 < theta + 1)
    (hval : ∀ (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0),
      HasThetaValenceEquality f hf)
    (g : AutomorphicSeries kappa theta epsilon) (hg : g ≠ 0)
    (f : AutomorphicSeries kappa theta epsilon) :
    ∃ c : ℂ, f = c • g := by
  have hgzero : AutomorphicSeries.coeff g 0 ≠ 0 :=
    coeff_zero_ne_zero_of_valence hrange g hg (hval g hg)
  let c : ℂ := AutomorphicSeries.coeff f 0 / AutomorphicSeries.coeff g 0
  let d : AutomorphicSeries kappa theta epsilon := f - c • g
  have hdzero : AutomorphicSeries.coeff d 0 = 0 := by
    change AutomorphicSeries.coeff f 0 -
      c * AutomorphicSeries.coeff g 0 = 0
    dsimp only [c]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hgzero).symm
  have hd : d = 0 := by
    by_contra hdne
    exact (coeff_zero_ne_zero_of_valence hrange d hdne (hval d hdne)) hdzero
  refine ⟨c, ?_⟩
  exact sub_eq_zero.mp hd

/-- The exact valence equality implies the advertised dimension upper bound, without importing
the principal quotient-rigidity classification. -/
theorem finrank_automorphicSeries_le_one_of_uniform_valence
    {kappa theta : ℝ} {epsilon : ℂ}
    (hrange : kappa / 4 < theta + 1)
    (hval : ∀ (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0),
      HasThetaValenceEquality f hf) :
    Module.finrank ℂ (AutomorphicSeries kappa theta epsilon) ≤ 1 := by
  by_cases hzero : Nontrivial (AutomorphicSeries kappa theta epsilon)
  · let _ := hzero
    obtain ⟨g, hg⟩ := exists_ne (0 : AutomorphicSeries kappa theta epsilon)
    let L : ℂ →ₗ[ℂ] AutomorphicSeries kappa theta epsilon :=
      LinearMap.toSpanSingleton ℂ _ g
    have hsurj : Function.Surjective L := by
      intro f
      obtain ⟨c, hc⟩ := eq_smul_of_uniform_valence hrange hval g hg f
      refine ⟨c, ?_⟩
      rw [LinearMap.toSpanSingleton_apply]
      exact hc.symm
    simpa using LinearMap.finrank_le_finrank_of_surjective hsurj
  · let _ : Subsingleton (AutomorphicSeries kappa theta epsilon) :=
      not_nontrivial_iff_subsingleton.mp hzero
    rw [Module.finrank_zero_of_subsingleton]
    norm_num

end

end MeyerProblem.Appendix
