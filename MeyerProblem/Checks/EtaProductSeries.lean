import MeyerProblem.Series.EtaProductSeries
import Mathlib.Util.AssertNoSorry

/-!
# Generalized eta-product automorphic-series regression checks
-/

namespace MeyerProblem.Checks

noncomputable section

open MeyerProblem.AutomorphicSeries

example (kappa theta : ℝ)
    (hcoeff : PolynomialGrowth (Eta.generalizedEtaCoeff kappa theta)) :
    AutomorphicSeries kappa theta (1 : ℂ) :=
  etaProductAutomorphicSeries kappa theta hcoeff

example (kappa theta : ℝ)
    (hcoeff : PolynomialGrowth (Eta.generalizedEtaCoeff kappa theta)) (n : ℕ) :
    coeff (etaProductAutomorphicSeries kappa theta hcoeff) n =
      Eta.generalizedEtaCoeff kappa theta n :=
  coeff_etaProductAutomorphicSeries kappa theta hcoeff n

example (kappa theta : ℝ)
    (hcoeff : PolynomialGrowth (Eta.generalizedEtaCoeff kappa theta))
    (z : UpperHalfPlane) :
    toFun (etaProductAutomorphicSeries kappa theta hcoeff) z =
      Eta.generalizedEtaProduct kappa theta z :=
  toFun_etaProductAutomorphicSeries kappa theta hcoeff z

example (kappa theta : ℝ)
    (hcoeff : PolynomialGrowth (Eta.generalizedEtaCoeff kappa theta))
    (z : UpperHalfPlane) :
    toFun (etaProductAutomorphicSeries kappa theta hcoeff) ((1 : ℝ) +ᵥ z) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * theta) *
        toFun (etaProductAutomorphicSeries kappa theta hcoeff) z :=
  etaProductAutomorphicSeries_translate_one kappa theta hcoeff z

example (kappa theta : ℝ)
    (hcoeff : PolynomialGrowth (Eta.generalizedEtaCoeff kappa theta))
    (z : UpperHalfPlane) :
    toFun (etaProductAutomorphicSeries kappa theta hcoeff) (W4 z) =
      rightHalfPower (upperToRightHalfPlane z) kappa *
        toFun (etaProductAutomorphicSeries kappa theta hcoeff) z :=
  etaProductAutomorphicSeries_fricke kappa theta hcoeff z

example (kappa theta : ℝ)
    (hcoeff : PolynomialGrowth (Eta.generalizedEtaCoeff kappa theta)) :
    coeff (etaProductAutomorphicSeries kappa theta hcoeff) 0 = 1 :=
  coeff_zero_etaProductAutomorphicSeries kappa theta hcoeff

example (kappa theta : ℝ)
    (hcoeff : PolynomialGrowth (Eta.generalizedEtaCoeff kappa theta)) :
    coeff (etaProductAutomorphicSeries kappa theta hcoeff) 0 ≠ 0 :=
  coeff_zero_etaProductAutomorphicSeries_ne_zero kappa theta hcoeff

example (kappa theta : ℝ)
    (hcoeff : PolynomialGrowth (Eta.generalizedEtaCoeff kappa theta)) :
    etaProductAutomorphicSeries kappa theta hcoeff ≠ 0 :=
  etaProductAutomorphicSeries_ne_zero kappa theta hcoeff

example (kappa theta : ℝ)
    (hcoeff : PolynomialGrowth (Eta.generalizedEtaCoeff kappa theta)) :
    ∃ f : AutomorphicSeries kappa theta (1 : ℂ),
      (∀ n : ℕ, coeff f n = Eta.generalizedEtaCoeff kappa theta n) ∧
        (∀ z : UpperHalfPlane, toFun f z = Eta.generalizedEtaProduct kappa theta z) ∧
          coeff f 0 ≠ 0 :=
  exists_etaProductAutomorphicSeries kappa theta hcoeff

assert_no_sorry MeyerProblem.etaProductCoefficientSequence
assert_no_sorry MeyerProblem.etaProductCoefficientSequence_apply
assert_no_sorry MeyerProblem.etaProductCoefficientSequence_sum_eq
assert_no_sorry MeyerProblem.W4_eq_etaFrickeFour
assert_no_sorry MeyerProblem.etaProductAutomorphicSeries
assert_no_sorry MeyerProblem.AutomorphicSeries.coeff_etaProductAutomorphicSeries
assert_no_sorry MeyerProblem.AutomorphicSeries.toFun_etaProductAutomorphicSeries
assert_no_sorry MeyerProblem.AutomorphicSeries.etaProductAutomorphicSeries_translate_one
assert_no_sorry MeyerProblem.AutomorphicSeries.etaProductAutomorphicSeries_fricke
assert_no_sorry MeyerProblem.AutomorphicSeries.coeff_zero_etaProductAutomorphicSeries
assert_no_sorry MeyerProblem.AutomorphicSeries.coeff_zero_etaProductAutomorphicSeries_ne_zero
assert_no_sorry MeyerProblem.AutomorphicSeries.etaProductAutomorphicSeries_ne_zero
assert_no_sorry MeyerProblem.exists_etaProductAutomorphicSeries

end

end MeyerProblem.Checks
