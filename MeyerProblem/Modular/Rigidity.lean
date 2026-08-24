import Mathlib.NumberTheory.ModularForms.NormTrace
import MeyerProblem.Modular.CuspClassification
import MeyerProblem.Modular.WeightZeroHalfCusp
import MeyerProblem.Modular.WeightZeroCusps
import MeyerProblem.Series.EtaProductExistence

/-!
# Weight-zero quotient rigidity

This file packages the generic final step of the quotient argument.  Once boundedness at the
half cusp is supplied, the already-proved bounds at infinity and zero, together with the exhaustive
three-cusp classification, make the quotient a standard weight-zero modular form.  Mathlib's
weight-zero constancy theorem then gives the required rigidity.
-/

namespace MeyerProblem

noncomputable section

open Complex Matrix Matrix.SpecialLinearGroup OnePoint
open scoped Manifold MatrixGroups ModularForm

namespace Modular

variable {kappa theta : ℝ} {epsilon : ℂ}

/-- Weight-zero invariance expressed in mathlib's slash-action language. -/
theorem weightZeroQuotient_slash_zero
    (f : AutomorphicSeries kappa theta epsilon) (hepsilon : epsilon ^ 2 = 1)
    (gamma : SL(2, ℤ)) (hgamma : gamma ∈ Gamma0Four) :
    weightZeroQuotient f ∣[(0 : ℤ)] gamma = weightZeroQuotient f := by
  funext z
  rw [ModularForm.SL_slash_apply]
  simpa using weightZeroQuotient_invariant f hepsilon gamma hgamma z

/-- Boundedness at the three concrete cusp representatives implies boundedness at every cusp. -/
theorem weightZeroQuotient_isBoundedAt_all_cusps
    (f : AutomorphicSeries kappa theta epsilon) (hepsilon : epsilon ^ 2 = 1)
    (hhalf : OnePoint.IsBoundedAt halfCusp (weightZeroQuotient f) 0)
    {c : OnePoint ℝ}
    (hc : IsCusp c (Gamma0Four : Subgroup (GL (Fin 2) ℝ))) :
    OnePoint.IsBoundedAt c (weightZeroQuotient f) 0 := by
  apply cusp_property_of_three_representatives
      (fun c ↦ OnePoint.IsBoundedAt c (weightZeroQuotient f) 0) ?_
      (weightZeroQuotient_isBoundedAt_infinity f)
      (weightZeroQuotient_isBoundedAt_zero f) hhalf hc
  intro gamma hgamma c'
  rw [OnePoint.IsBoundedAt.smul_iff]
  rw [show weightZeroQuotient f ∣[(0 : ℤ)] toRealGL gamma =
      weightZeroQuotient f from weightZeroQuotient_slash_zero f hepsilon gamma hgamma]

/-- The weight-zero quotient bundled as a standard modular form. -/
def quotientModularForm
    (f : AutomorphicSeries kappa theta epsilon) (hepsilon : epsilon ^ 2 = 1)
    (hhalf : OnePoint.IsBoundedAt halfCusp (weightZeroQuotient f) 0) :
    ModularForm (Gamma0Four : Subgroup (GL (Fin 2) ℝ)) 0 where
  toFun := weightZeroQuotient f
  slash_action_eq' gamma hgamma := by
    rcases hgamma with ⟨delta, hdelta, rfl⟩
    exact weightZeroQuotient_slash_zero f hepsilon delta hdelta
  holo' := mdifferentiable_weightZeroQuotient f
  bdd_at_cusps' hc :=
    weightZeroQuotient_isBoundedAt_all_cusps f hepsilon hhalf hc

/-- A quotient bounded at the half cusp is constant on the upper half-plane. -/
theorem exists_weightZeroQuotient_eq_const
    (f : AutomorphicSeries kappa theta epsilon) (hepsilon : epsilon ^ 2 = 1)
    (hhalf : OnePoint.IsBoundedAt halfCusp (weightZeroQuotient f) 0) :
    ∃ c : ℂ, weightZeroQuotient f = Function.const UpperHalfPlane c := by
  obtain ⟨c, hc⟩ :=
    ModularForm.eq_const_of_weight_zero (quotientModularForm f hepsilon hhalf)
  exact ⟨c, hc⟩

/-- If the Fricke sign is not `1`, constancy forces the entire automorphic series to vanish. -/
theorem automorphicSeries_eq_zero_of_epsilon_ne_one
    (f : AutomorphicSeries kappa theta epsilon) (hepsilon : epsilon ^ 2 = 1)
    (hhalf : OnePoint.IsBoundedAt halfCusp (weightZeroQuotient f) 0)
    (hepsilonOne : epsilon ≠ 1) : f = 0 := by
  obtain ⟨c, hc⟩ := exists_weightZeroQuotient_eq_const f hepsilon hhalf
  have hfricke := weightZeroQuotient_W4 f UpperHalfPlane.I
  rw [congrFun hc (W4 UpperHalfPlane.I), congrFun hc UpperHalfPlane.I] at hfricke
  simp only [Function.const_apply] at hfricke
  have hcZero : c = 0 := by
    have hprod : (1 - epsilon) * c = 0 := by
      linear_combination hfricke
    exact (mul_eq_zero.mp hprod).resolve_left
      (sub_ne_zero.mpr (Ne.symm hepsilonOne))
  apply AutomorphicSeries.toFun_injective
  funext z
  rw [AutomorphicSeries.toFun_zero]
  have hz := congrFun hc z
  simp only [Function.const_apply, hcZero] at hz
  rcases div_eq_zero_iff.mp hz with hnum | hden
  · exact hnum
  · exact (Eta.generalizedEtaProduct_ne_zero kappa theta z hden).elim

/-- In the positive Fricke sector, constancy identifies a series with a scalar multiple of the
canonical eta-product series whenever its coefficient-growth theorem is available. -/
theorem automorphicSeries_eq_smul_etaProduct
    (f : AutomorphicSeries kappa theta (1 : ℂ))
    (hhalf : OnePoint.IsBoundedAt halfCusp (weightZeroQuotient f) 0)
    (hcoeff : PolynomialGrowth (Eta.generalizedEtaCoeff kappa theta)) :
    ∃ c : ℂ, f = c • etaProductAutomorphicSeries kappa theta hcoeff := by
  obtain ⟨c, hc⟩ := exists_weightZeroQuotient_eq_const f (by norm_num) hhalf
  refine ⟨c, AutomorphicSeries.toFun_injective ?_⟩
  funext z
  rw [AutomorphicSeries.toFun_smul,
    AutomorphicSeries.toFun_etaProductAutomorphicSeries]
  have hz := congrFun hc z
  simp only [Function.const_apply] at hz
  exact (div_eq_iff (Eta.generalizedEtaProduct_ne_zero kappa theta z)).mp hz

/-- In the roadmap parameter range with nonnegative half-cusp order, every positive-sign series
is a scalar multiple of the canonical in-range eta-product series. -/
theorem automorphicSeries_eq_smul_etaProductInRange
    (f : AutomorphicSeries kappa theta (1 : ℂ))
    (hkappa0 : 0 < kappa) (hkappa2 : kappa < 2)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hs : 0 ≤ kappa / 2 - 2 * theta)
    (hhalf : OnePoint.IsBoundedAt halfCusp (weightZeroQuotient f) 0) :
    ∃ c : ℂ, f = c • etaProductAutomorphicSeriesInRange kappa theta
      hkappa0 hkappa2 htheta0 htheta1 hs := by
  simpa only [etaProductAutomorphicSeriesInRange] using
    automorphicSeries_eq_smul_etaProduct f hhalf
      (Modular.polynomialGrowth_generalizedEtaCoeff
        hkappa0 hkappa2 htheta0 htheta1 hs)

/-- In the roadmap range, the normalized half-cusp order is strictly below the first possible
integral pole. -/
theorem cuspHalfOrder_lt_one_of_range
    {kappa theta : ℝ} (hkappa2 : kappa < 2) (htheta0 : 0 < theta) :
    cuspHalfOrder kappa theta < 1 := by
  simp only [cuspHalfOrder]
  linarith

/-- The half-cusp boundedness hypothesis needed by weight-zero rigidity is automatic throughout
the roadmap parameter range. -/
theorem weightZeroQuotient_isBoundedAt_halfCusp_of_range
    (f : AutomorphicSeries kappa theta epsilon)
    (hkappa0 : 0 < kappa) (hkappa2 : kappa < 2)
    (htheta0 : 0 < theta) (hepsilon : epsilon ^ 2 = 1) :
    OnePoint.IsBoundedAt halfCusp (weightZeroQuotient f) 0 :=
  weightZeroQuotient_isBoundedAt_halfCusp f hkappa0.le htheta0.le hepsilon
    (cuspHalfOrder_lt_one_of_range hkappa2 htheta0)

/-- Every negative-Fricke-sign automorphic series in the roadmap range vanishes. -/
theorem negativeAutomorphicSeries_eq_zero
    (f : AutomorphicSeries kappa theta (-1 : ℂ))
    (hkappa0 : 0 < kappa) (hkappa2 : kappa < 2) (htheta0 : 0 < theta) :
    f = 0 := by
  apply automorphicSeries_eq_zero_of_epsilon_ne_one f (by norm_num)
    (weightZeroQuotient_isBoundedAt_halfCusp_of_range
      f hkappa0 hkappa2 htheta0 (by norm_num))
  norm_num

/-- A positive-sign automorphic series vanishes when the normalized half-cusp order is negative. -/
theorem positiveAutomorphicSeries_eq_zero_of_order_neg
    (f : AutomorphicSeries kappa theta (1 : ℂ))
    (hkappa0 : 0 < kappa) (hkappa2 : kappa < 2)
    (htheta0 : 0 < theta) (hs : cuspHalfOrder kappa theta < 0) :
    f = 0 := by
  have hhalf := weightZeroQuotient_isBoundedAt_halfCusp_of_range
    f hkappa0 hkappa2 htheta0 (by norm_num)
  obtain ⟨c, hc⟩ := exists_weightZeroQuotient_eq_const f (by norm_num) hhalf
  have hzero := halfCuspQuotientPullback_isZeroAtImInfty_of_order_neg
    f hkappa0.le htheta0.le (by norm_num) hs
  have hpullback :
      halfCuspQuotientPullback f = Function.const UpperHalfPlane c := by
    funext z
    change weightZeroQuotient f (sigma • z) = c
    simpa only [Function.const_apply] using congrFun hc (sigma • z)
  rw [hpullback] at hzero
  have hcZero : c = 0 := by
    exact tendsto_nhds_unique tendsto_const_nhds hzero
  apply AutomorphicSeries.toFun_injective
  funext z
  rw [AutomorphicSeries.toFun_zero]
  have hz := congrFun hc z
  simp only [Function.const_apply, hcZero] at hz
  rcases div_eq_zero_iff.mp hz with hnum | hden
  · exact hnum
  · exact (Eta.generalizedEtaProduct_ne_zero kappa theta z hden).elim

/-- For nonnegative half-cusp order, every positive-sign series is a scalar multiple of the
canonical eta-product series. -/
theorem positiveAutomorphicSeries_eq_smul_of_order_nonneg
    (f : AutomorphicSeries kappa theta (1 : ℂ))
    (hkappa0 : 0 < kappa) (hkappa2 : kappa < 2)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hs : 0 ≤ cuspHalfOrder kappa theta) :
    ∃ c : ℂ, f = c • etaProductAutomorphicSeriesInRange kappa theta
      hkappa0 hkappa2 htheta0 htheta1 (by simpa [cuspHalfOrder] using hs) := by
  apply automorphicSeries_eq_smul_etaProductInRange f
    hkappa0 hkappa2 htheta0 htheta1
    (by simpa [cuspHalfOrder] using hs)
  exact weightZeroQuotient_isBoundedAt_halfCusp_of_range
    f hkappa0 hkappa2 htheta0 (by norm_num)

/-- Roadmap gate R11, formalizing the generalized eta-product rigidity theorem in the paper's
section *Automorphic quotient rigidity*: below the threshold the space vanishes; at and above the
threshold it is generated by the canonical eta product. -/
theorem automorphicSeries_rigidity
    (f : AutomorphicSeries kappa theta (1 : ℂ))
    (hkappa0 : 0 < kappa) (hkappa2 : kappa < 2)
    (htheta0 : 0 < theta) (htheta1 : theta < 1) :
    (cuspHalfOrder kappa theta < 0 ∧ f = 0) ∨
      ∃ hs : 0 ≤ cuspHalfOrder kappa theta,
        ∃ c : ℂ, f = c • etaProductAutomorphicSeriesInRange kappa theta
          hkappa0 hkappa2 htheta0 htheta1
            (by simpa [cuspHalfOrder] using hs) := by
  rcases lt_or_ge (cuspHalfOrder kappa theta) 0 with hs | hs
  · exact Or.inl ⟨hs,
      positiveAutomorphicSeries_eq_zero_of_order_neg
        f hkappa0 hkappa2 htheta0 hs⟩
  · exact Or.inr ⟨hs,
      positiveAutomorphicSeries_eq_smul_of_order_nonneg
        f hkappa0 hkappa2 htheta0 htheta1 hs⟩

end Modular

end

end MeyerProblem
