import MeyerProblem.Eta.QExpansion
import MeyerProblem.Series.AutomorphicSeries

/-!
# The generalized eta product as a conditional automorphic series

The canonical q-expansion coefficients of the generalized eta product are already available
without a growth theorem.  This file packages them as an `AutomorphicSeries κ θ 1` under the
single explicit hypothesis that those coefficients have polynomial growth.  A later cusp-growth
argument can therefore make the construction unconditional simply by supplying that theorem.
-/

namespace MeyerProblem

noncomputable section

open Complex

/-- The canonical eta-product coefficients bundled as a polynomial-growth sequence.  Polynomial
growth is an explicit input and is not hidden in the definition. -/
def etaProductCoefficientSequence (kappa theta : ℝ)
    (hcoeff : PolynomialGrowth (Eta.generalizedEtaCoeff kappa theta)) :
    PolynomialGrowthSequence :=
  ⟨Eta.generalizedEtaCoeff kappa theta, hcoeff⟩

@[simp]
theorem etaProductCoefficientSequence_apply (kappa theta : ℝ)
    (hcoeff : PolynomialGrowth (Eta.generalizedEtaCoeff kappa theta)) (n : ℕ) :
    (etaProductCoefficientSequence kappa theta hcoeff).val n =
      Eta.generalizedEtaCoeff kappa theta n :=
  rfl

/-- The shifted q-series of the bundled coefficients is exactly the generalized eta product. -/
theorem etaProductCoefficientSequence_sum_eq (kappa theta : ℝ)
    (hcoeff : PolynomialGrowth (Eta.generalizedEtaCoeff kappa theta))
    (z : UpperHalfPlane) :
    ShiftedQSeries.onUpperHalfPlane
        (etaProductCoefficientSequence kappa theta hcoeff) theta z =
      Eta.generalizedEtaProduct kappa theta z := by
  have hsum := (Eta.hasSum_generalizedEtaProduct kappa theta z).tsum_eq
  simpa only [ShiftedQSeries.onUpperHalfPlane, ShiftedQSeries.sum,
    ShiftedQSeries.term, etaProductCoefficientSequence] using hsum

/-- The two level-four Fricke maps used by the eta-product and automorphic-series APIs agree. -/
theorem W4_eq_etaFrickeFour (z : UpperHalfPlane) :
    W4 z = Eta.frickeFour z := by
  apply UpperHalfPlane.ext
  simp only [W4_coe, Eta.frickeFour_coe]
  field_simp [z.ne_zero]

/-- Conditional construction of the generalized eta product in `A¹_{κ,θ}`.  The only
unproved input is the displayed polynomial-growth hypothesis on its canonical coefficients. -/
def etaProductAutomorphicSeries (kappa theta : ℝ)
    (hcoeff : PolynomialGrowth (Eta.generalizedEtaCoeff kappa theta)) :
    AutomorphicSeries kappa theta (1 : ℂ) :=
  ⟨etaProductCoefficientSequence kappa theta hcoeff, by
    intro z
    rw [etaProductCoefficientSequence_sum_eq,
      etaProductCoefficientSequence_sum_eq, W4_eq_etaFrickeFour]
    norm_num
    exact Eta.generalizedEtaProduct_frickeFour kappa theta z⟩

namespace AutomorphicSeries

@[simp]
theorem coeff_etaProductAutomorphicSeries (kappa theta : ℝ)
    (hcoeff : PolynomialGrowth (Eta.generalizedEtaCoeff kappa theta)) (n : ℕ) :
    coeff (etaProductAutomorphicSeries kappa theta hcoeff) n =
      Eta.generalizedEtaCoeff kappa theta n :=
  rfl

@[simp]
theorem toFun_etaProductAutomorphicSeries (kappa theta : ℝ)
    (hcoeff : PolynomialGrowth (Eta.generalizedEtaCoeff kappa theta))
    (z : UpperHalfPlane) :
    toFun (etaProductAutomorphicSeries kappa theta hcoeff) z =
      Eta.generalizedEtaProduct kappa theta z :=
  etaProductCoefficientSequence_sum_eq kappa theta hcoeff z

/-- The translation law of the conditional automorphic series agrees with the exact eta-product
translation law, with shift `θ` and no additional multiplier. -/
theorem etaProductAutomorphicSeries_translate_one (kappa theta : ℝ)
    (hcoeff : PolynomialGrowth (Eta.generalizedEtaCoeff kappa theta))
    (z : UpperHalfPlane) :
    toFun (etaProductAutomorphicSeries kappa theta hcoeff) ((1 : ℝ) +ᵥ z) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * theta) *
        toFun (etaProductAutomorphicSeries kappa theta hcoeff) z := by
  rw [toFun_etaProductAutomorphicSeries, toFun_etaProductAutomorphicSeries]
  exact Eta.generalizedEtaProduct_vadd_one kappa theta z

/-- The defining Fricke law has exact sign `ε = 1`. -/
theorem etaProductAutomorphicSeries_fricke (kappa theta : ℝ)
    (hcoeff : PolynomialGrowth (Eta.generalizedEtaCoeff kappa theta))
    (z : UpperHalfPlane) :
    toFun (etaProductAutomorphicSeries kappa theta hcoeff) (W4 z) =
      rightHalfPower (upperToRightHalfPlane z) kappa *
        toFun (etaProductAutomorphicSeries kappa theta hcoeff) z := by
  simpa using fricke (etaProductAutomorphicSeries kappa theta hcoeff) z

/-- The canonical constant coefficient is exactly one. -/
@[simp]
theorem coeff_zero_etaProductAutomorphicSeries (kappa theta : ℝ)
    (hcoeff : PolynomialGrowth (Eta.generalizedEtaCoeff kappa theta)) :
    coeff (etaProductAutomorphicSeries kappa theta hcoeff) 0 = 1 := by
  rw [coeff_etaProductAutomorphicSeries, Eta.generalizedEtaCoeff_zero]

theorem coeff_zero_etaProductAutomorphicSeries_ne_zero (kappa theta : ℝ)
    (hcoeff : PolynomialGrowth (Eta.generalizedEtaCoeff kappa theta)) :
    coeff (etaProductAutomorphicSeries kappa theta hcoeff) 0 ≠ 0 := by
  rw [coeff_zero_etaProductAutomorphicSeries]
  exact one_ne_zero

theorem etaProductAutomorphicSeries_ne_zero (kappa theta : ℝ)
    (hcoeff : PolynomialGrowth (Eta.generalizedEtaCoeff kappa theta)) :
    etaProductAutomorphicSeries kappa theta hcoeff ≠ 0 := by
  intro hzero
  have hcoeffZero := congrArg (fun f : AutomorphicSeries kappa theta (1 : ℂ) ↦ coeff f 0) hzero
  rw [coeff_zero_etaProductAutomorphicSeries, coeff_zero] at hcoeffZero
  exact one_ne_zero hcoeffZero

end AutomorphicSeries

/-- Conditional existence API.  Its sole hypothesis is precisely the future coefficient-growth
theorem's expected conclusion. -/
theorem exists_etaProductAutomorphicSeries (kappa theta : ℝ)
    (hcoeff : PolynomialGrowth (Eta.generalizedEtaCoeff kappa theta)) :
    ∃ f : AutomorphicSeries kappa theta (1 : ℂ),
      (∀ n : ℕ, AutomorphicSeries.coeff f n = Eta.generalizedEtaCoeff kappa theta n) ∧
        (∀ z : UpperHalfPlane,
          AutomorphicSeries.toFun f z = Eta.generalizedEtaProduct kappa theta z) ∧
            AutomorphicSeries.coeff f 0 ≠ 0 := by
  refine ⟨etaProductAutomorphicSeries kappa theta hcoeff, ?_, ?_, ?_⟩
  · exact AutomorphicSeries.coeff_etaProductAutomorphicSeries kappa theta hcoeff
  · exact AutomorphicSeries.toFun_etaProductAutomorphicSeries kappa theta hcoeff
  · exact AutomorphicSeries.coeff_zero_etaProductAutomorphicSeries_ne_zero kappa theta hcoeff

end

end MeyerProblem
