import MeyerProblem.Appendix.ThetaGeometry
import MeyerProblem.Appendix.CuspOne
import MeyerProblem.Appendix.GreenValence
import MeyerProblem.Appendix.Valence

/-!
# Global data for the theta-group valence calculation

This module assembles the genuinely global quantities which occur in the theta-group valence
formula.  In particular, it constructs the width-two expansion at infinity directly from the
coefficient sequence, identifies its order with `theta + firstNonzeroIndex`, and packages the
actual analytic divisor on compact theta truncations.  The curvature integral over the theta
region is also evaluated exactly.

No valence equality is assumed or asserted in this foundational module.  The completed appendix
derives it in `ThetaValenceFormula` from Tau Ceti's generalized argument principle on the explicit
theta contour.  The definitions below also isolate the inputs that an alternative
Poincare--Lelong/Green proof would consume.
-/

namespace MeyerProblem.Appendix

noncomputable section

open Complex Filter Set
open scoped ENat Manifold MatrixGroups UpperHalfPlane

/-! ## The exact expansion at infinity -/

/-- Removing the fractional exponent `theta` from the theta-rescaled series gives its genuinely
width-two periodic part at the cusp at infinity. -/
def thetaInfinityPeriodicPart
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * Complex.I * theta * (z : ℂ)) *
    thetaRescaledFun f z

/-- The width-two periodic part is exactly the unshifted coefficient series evaluated at `z/2`.
This identity fixes the normalization of the cusp order without an asymptotic convention. -/
theorem thetaInfinityPeriodicPart_eq_unshifted
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) :
    thetaInfinityPeriodicPart f z =
      ShiftedQSeries.onUpperHalfPlane f.1 0 (thetaHalf z) := by
  unfold thetaInfinityPeriodicPart thetaRescaledFun AutomorphicSeries.toFun
  unfold ShiftedQSeries.onUpperHalfPlane
  rw [ShiftedQSeries.sum_eq_exp_mul_sum_zero]
  simp only [thetaHalf_coe]
  have hexponent :
      2 * (Real.pi : ℂ) * Complex.I * theta * ((z : ℂ) / 2) =
        (Real.pi : ℂ) * Complex.I * theta * (z : ℂ) := by ring
  rw [hexponent]
  have hcancel :
      Complex.exp (-(Real.pi : ℂ) * Complex.I * theta * (z : ℂ)) *
        Complex.exp ((Real.pi : ℂ) * Complex.I * theta * (z : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    convert Complex.exp_zero
    ring
  rw [← mul_assoc, hcancel, one_mul]

/-- The width-one local parameter at `z/2` is the width-two parameter at `z`. -/
theorem qParam_thetaHalf_eq_qParam_two (z : UpperHalfPlane) :
    Function.Periodic.qParam 1 (thetaHalf z : ℂ) =
      Function.Periodic.qParam 2 (z : ℂ) := by
  simp only [Function.Periodic.qParam, thetaHalf_coe]
  congr 1
  push_cast
  ring

/-- The formal width-two expansion at infinity.  Its coefficients are definitionally the
coefficient-level data of the automorphic series. -/
def thetaInfinityQExpansion
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) : PowerSeries ℂ :=
  PowerSeries.mk (AutomorphicSeries.coeff f)

@[simp]
theorem thetaInfinityQExpansion_coeff
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (n : ℕ) :
    (thetaInfinityQExpansion f).coeff n = AutomorphicSeries.coeff f n := by
  simp [thetaInfinityQExpansion]

/-- Evaluation of the exact width-two expansion at infinity. -/
theorem hasSum_thetaInfinityQExpansion
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) :
    HasSum (fun n : ℕ ↦
      (thetaInfinityQExpansion f).coeff n •
        Function.Periodic.qParam 2 (z : ℂ) ^ n)
      (thetaInfinityPeriodicPart f z) := by
  have h := ShiftedQSeries.hasSum_unshifted_qExpansion f.1 (thetaHalf z)
  rw [thetaInfinityPeriodicPart_eq_unshifted]
  simpa only [thetaInfinityQExpansion_coeff, AutomorphicSeries.coeff_apply,
    qParam_thetaHalf_eq_qParam_two] using h

/-- The expansion at infinity is nonzero when the coefficient-level form is nonzero. -/
theorem thetaInfinityQExpansion_ne_zero
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) :
    thetaInfinityQExpansion f ≠ 0 := by
  intro hzero
  have hcoeff := congrArg
    (PowerSeries.coeff (firstNonzeroIndex f hf)) hzero
  apply coeff_firstNonzeroIndex_ne_zero f hf
  simpa [thetaInfinityQExpansion] using hcoeff

/-- The formal order of the actual infinity expansion is the first nonzero coefficient index. -/
theorem thetaInfinityQExpansion_order_eq_firstNonzeroIndex
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) :
    (thetaInfinityQExpansion f).order = firstNonzeroIndex f hf := by
  apply PowerSeries.order_eq_nat.mpr
  refine ⟨?_, ?_⟩
  · simpa using coeff_firstNonzeroIndex_ne_zero f hf
  · intro n hn
    rw [thetaInfinityQExpansion_coeff]
    have hmin := Nat.find_min (exists_coeff_ne_zero_of_ne_zero f hf) hn
    simpa using hmin

/-- The genuine order at infinity: fractional shift plus the first integral exponent. -/
def thetaInfinityOrder
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) : ℝ :=
  theta + firstNonzeroIndex f hf

theorem thetaInfinityOrder_eq
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) :
    thetaInfinityOrder f hf =
      theta + (thetaInfinityQExpansion f).order.toNat := by
  rw [thetaInfinityOrder,
    thetaInfinityQExpansion_order_eq_firstNonzeroIndex f hf]
  simp

theorem thetaInfinityOrder_nonneg
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (htheta : 0 ≤ theta) :
    0 ≤ thetaInfinityOrder f hf :=
  add_nonneg htheta (Nat.cast_nonneg _)

/-! ## Actual compact divisor masses -/

/-- The total analytic divisor mass in a closed theta truncation.  It is an integer because it is
the finite sum of genuine analytic orders; no zero list is supplied as data. -/
def thetaTruncatedDivisorMass
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (Y₀ Y₁ : ℝ) : ℤ :=
  ∑ᶠ z : ℂ,
    MeromorphicOn.divisor (thetaComplexRescaledFun f)
      (closedTruncatedThetaDomain Y₀ Y₁) z

/-- The compactly truncated divisor has finite support. -/
theorem finiteSupport_thetaTruncatedDivisor
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) {Y₀ Y₁ : ℝ}
    (hY₀ : 0 ≤ Y₀) :
    (MeromorphicOn.divisor (thetaComplexRescaledFun f)
      (closedTruncatedThetaDomain Y₀ Y₁)).support.Finite :=
  finiteSupport_thetaDivisor_on_compact f
    (isCompact_closedTruncatedThetaDomain hY₀)

/-- Every compactly truncated divisor mass is nonnegative when the lower height is positive. -/
theorem thetaTruncatedDivisorMass_nonneg
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) {Y₀ Y₁ : ℝ}
    (hY₀ : 0 < Y₀) :
    0 ≤ thetaTruncatedDivisorMass f Y₀ Y₁ := by
  unfold thetaTruncatedDivisorMass
  apply finsum_nonneg
  exact MeromorphicOn.AnalyticOnNhd.divisor_nonneg
    ((analyticOnNhd_thetaComplexRescaledFun f).mono
      (closedTruncatedThetaDomain_subset_upperHalfPlaneSet hY₀))

/-- The divisor on a positive-height closed truncation evaluates to the genuine natural-valued
interior order at each point of that truncation. -/
theorem thetaTruncatedDivisor_apply_eq_interiorOrder
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    {Y₀ Y₁ : ℝ} (hY₀ : 0 < Y₀) (z : UpperHalfPlane)
    (hz : (z : ℂ) ∈ closedTruncatedThetaDomain Y₀ Y₁) :
    MeromorphicOn.divisor (thetaComplexRescaledFun f)
        (closedTruncatedThetaDomain Y₀ Y₁) (z : ℂ) =
      thetaInteriorOrder f hf z := by
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply
    ((analyticOnNhd_thetaComplexRescaledFun f).mono
      (closedTruncatedThetaDomain_subset_upperHalfPlaneSet hY₀)) hz]
  rw [← natCast_thetaInteriorOrder f hf z]
  simp

/-- The total analytic divisor mass in the strict (unpaired-boundary-free) theta truncation.
This is the finite sum of the other interior zero orders occurring between the two heights. -/
def thetaTruncatedInteriorDivisorMass
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (Y₀ Y₁ : ℝ) : ℤ :=
  ∑ᶠ z : ℂ,
    MeromorphicOn.divisor (thetaComplexRescaledFun f)
      (truncatedThetaDomain Y₀ Y₁) z

/-- The strict truncated interior divisor has finite support.  Compactness is supplied by the
containing closed truncation; this is the exact finiteness needed before puncturing the domain. -/
theorem finiteSupport_thetaTruncatedInteriorDivisor
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) {Y₀ Y₁ : ℝ}
    (hY₀ : 0 < Y₀) :
    (MeromorphicOn.divisor (thetaComplexRescaledFun f)
      (truncatedThetaDomain Y₀ Y₁)).support.Finite := by
  apply MeromorphicOn.divisor_support_finite_of_subset
    ((analyticOnNhd_thetaComplexRescaledFun f).mono
      (closedTruncatedThetaDomain_subset_upperHalfPlaneSet hY₀)).meromorphicOn
    (isCompact_closedTruncatedThetaDomain hY₀.le)
  intro z hz
  exact ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩

/-- The strict interior divisor mass is nonnegative. -/
theorem thetaTruncatedInteriorDivisorMass_nonneg
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) {Y₀ Y₁ : ℝ}
    (hY₀ : 0 ≤ Y₀) :
    0 ≤ thetaTruncatedInteriorDivisorMass f Y₀ Y₁ := by
  unfold thetaTruncatedInteriorDivisorMass
  apply finsum_nonneg
  exact MeromorphicOn.AnalyticOnNhd.divisor_nonneg
    ((analyticOnNhd_thetaComplexRescaledFun f).mono
      (truncatedThetaDomain_subset_upperHalfPlaneSet hY₀))

/-- At a point of the strict truncation, its divisor is the genuine analytic interior order. -/
theorem thetaTruncatedInteriorDivisor_apply_eq_interiorOrder
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    {Y₀ Y₁ : ℝ} (hY₀ : 0 ≤ Y₀) (z : UpperHalfPlane)
    (hz : (z : ℂ) ∈ truncatedThetaDomain Y₀ Y₁) :
    MeromorphicOn.divisor (thetaComplexRescaledFun f)
        (truncatedThetaDomain Y₀ Y₁) (z : ℂ) =
      thetaInteriorOrder f hf z := by
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply
    ((analyticOnNhd_thetaComplexRescaledFun f).mono
      (truncatedThetaDomain_subset_upperHalfPlaneSet hY₀)) hz]
  rw [← natCast_thetaInteriorOrder f hf z]
  simp

/-! ## The global curvature budget -/

/-- The curvature integral appearing on the smooth side of the theta Green calculation. -/
def thetaValenceCurvatureMass (kappa : ℝ) : ℝ :=
  (kappa / 2) * thetaFundamentalDomainHyperbolicArea

/-- The area computation makes the global curvature mass exactly `kappa * pi / 2`. -/
theorem thetaValenceCurvatureMass_eq (kappa : ℝ) :
    thetaValenceCurvatureMass kappa = kappa * Real.pi / 2 := by
  rw [thetaValenceCurvatureMass, thetaFundamentalDomainHyperbolicArea_eq_pi]
  ring

/-! ## Assembly of the genuine valence terms -/

/-- The left side of the desired valence identity, formed from the actual width-two infinity
expansion, the actual cusp-one expansion, the actual orbifold order at `i`, and a supplied real
mass for the remaining genuine interior divisor. -/
def thetaActualValenceSum
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta otherInteriorMass : ℝ) : ℝ :=
  thetaInfinityOrder f hf + thetaCuspOneOrder f delta +
    thetaEllipticOrbifoldOrder f hf + otherInteriorMass

/-- Every term of the actual valence sum is nonnegative under the natural shift hypothesis. -/
theorem thetaActualValenceSum_nonneg
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta otherInteriorMass : ℝ) (htheta : 0 ≤ theta)
    (hother : 0 ≤ otherInteriorMass) :
    0 ≤ thetaActualValenceSum f hf delta otherInteriorMass := by
  unfold thetaActualValenceSum
  exact add_nonneg
    (add_nonneg
      (add_nonneg (thetaInfinityOrder_nonneg f hf htheta)
        (thetaCuspOneOrder_nonneg f delta))
      (thetaEllipticOrbifoldOrder_nonneg f hf))
    hother

/-- Normalization bridge to the earlier arithmetic interface.  This equivalence is consumed by
the unconditional argument-principle proof in `ThetaValenceFormula`; it remains equally suitable
for an alternative Green proof. -/
theorem thetaValenceEquality_iff_actualValenceSum_eq
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta otherInteriorMass : ℝ) :
    ThetaValenceEquality kappa theta (firstNonzeroIndex f hf)
        (thetaCuspOneOrder f delta)
        (thetaInteriorOrder f hf UpperHalfPlane.I : ℝ)
        otherInteriorMass ↔
      thetaActualValenceSum f hf delta otherInteriorMass = kappa / 4 := by
  simp [ThetaValenceEquality, thetaActualValenceSum, thetaInfinityOrder,
    thetaEllipticOrbifoldOrder, add_assoc]

/-!
## Alternative Green-formula route

The direct Green-formula route would require a punctured Green formula for a bounded planar domain
whose boundary is a finite union of piecewise `C¹` paths.  In mathematical notation, for a finite
set `P`, a function `u` which is `C²` on `Ω \ P`, and local expansions

`u(z) = m p * log ‖z - p‖ + O(1)` at `p ∈ P`,

it must identify the limit of the outward normal flux on
`Ω \ ⋃ p, ball p r` with

`integral Ω (Δu) + 2 * pi * ∑ p, m p`.

Mathlib's current rectangle divergence theorem cannot express the circular arc, deleted disks,
or quotient side pairings in this application.  Instantiating such a lemma with
`thetaLogPeterssonNormComplex`, then using the proved `T²`/`S` invariance and the two exact cusp
orders, would give a second proof of
`thetaActualValenceSum f hf delta otherInteriorMass = kappa / 4`.  The project instead completes
the independent appendix through the generalized argument principle, without postulating this
additional analytic theorem.
-/

end

end MeyerProblem.Appendix
