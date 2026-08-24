import MeyerProblem.Appendix.Valence
import MeyerProblem.Classification.Main
import Mathlib.Util.AssertNoSorry

/-!
# Appendix/principal-classification agreement checks

These checks keep the optional valence argument honest at the boundary with the principal
classification.  Whenever the appendix's exact valence data supplies its conditional threshold
or negative-sign vanishing conclusion, the selected sector and dimension are exactly those of
the unconditional principal classification.
-/

namespace MeyerProblem.Checks.AppendixAgreement

open MeyerProblem.Appendix
open MeyerProblem.Classification

noncomputable section

/-- The conditional weight-`1/2` valence threshold selects the principal one-dimensional even
branch, including its canonical generator. -/
theorem halfWeight_valence_selects_principal_even_branch
    {theta cuspOne ellipticOrder otherOrders : ℝ} {m : ℕ}
    (htheta : 0 < theta)
    (hval : ThetaValenceEquality (1 / 2) theta m cuspOne ellipticOrder otherOrders)
    (hcusp : 0 ≤ cuspOne) (helliptic : 0 ≤ ellipticOrder)
    (hother : 0 ≤ otherOrders) :
    ∃ htheta8 : theta ≤ 1 / 8,
      MeyerSector htheta.le .one =
          Submodule.span ℂ {((evenGenerator theta htheta htheta8 :
            MeyerSector htheta.le .one) : MeyerSpace theta htheta.le)} ∧
        Module.finrank ℂ (MeyerSector htheta.le .one) = 1 := by
  have htheta8 :=
    theta_le_one_eighth_of_valence hval hcusp helliptic hother
  exact ⟨htheta8, evenSector_eq_span htheta htheta8,
    evenSector_finrank_eq_one htheta htheta8⟩

/-- The conditional weight-`3/2` valence threshold selects the principal one-dimensional odd
branch, including its canonical generator. -/
theorem threeHalfWeight_valence_selects_principal_odd_branch
    {theta cuspOne ellipticOrder otherOrders : ℝ} {m : ℕ}
    (htheta : 0 < theta)
    (hval : ThetaValenceEquality (3 / 2) theta m cuspOne ellipticOrder otherOrders)
    (hcusp : 0 ≤ cuspOne) (helliptic : 0 ≤ ellipticOrder)
    (hother : 0 ≤ otherOrders) :
    ∃ htheta38 : theta ≤ 3 / 8,
      MeyerSector htheta.le .negI =
          Submodule.span ℂ {((oddGenerator theta htheta htheta38 :
            MeyerSector htheta.le .negI) : MeyerSpace theta htheta.le)} ∧
        Module.finrank ℂ (MeyerSector htheta.le .negI) = 1 := by
  have htheta38 :=
    theta_le_three_eighths_of_valence hval hcusp helliptic hother
  exact ⟨htheta38, oddSector_eq_span htheta htheta38,
    oddSector_finrank_eq_one htheta htheta38⟩

/-- At weight `1/2`, conditional appendix vanishing has the same zero dimension as the
principal Fourier eigenvalue `-1` sector. -/
theorem halfWeight_negative_valence_finrank_agrees_with_negOneSector
    {theta : ℝ} (htheta : 0 < theta)
    (hval : ∀ (f : AutomorphicSeries (1 / 2) theta (-1 : ℂ)) (hf : f ≠ 0),
      HasNegativeThetaValenceEquality f hf) :
    Module.finrank ℂ (AutomorphicSeries (1 / 2) theta (-1 : ℂ)) =
      Module.finrank ℂ (MeyerSector htheta.le .negOne) := by
  rw [finrank_negativeAutomorphicSeries_eq_zero_of_valence htheta (by norm_num) hval,
    negOneSector_finrank_eq_zero htheta]

/-- At weight `3/2`, conditional appendix vanishing has the same zero dimension as the
principal Fourier eigenvalue `i` sector. -/
theorem threeHalfWeight_negative_valence_finrank_agrees_with_iSector
    {theta : ℝ} (htheta : 0 < theta)
    (hval : ∀ (f : AutomorphicSeries (3 / 2) theta (-1 : ℂ)) (hf : f ≠ 0),
      HasNegativeThetaValenceEquality f hf) :
    Module.finrank ℂ (AutomorphicSeries (3 / 2) theta (-1 : ℂ)) =
      Module.finrank ℂ (MeyerSector htheta.le .I) := by
  rw [finrank_negativeAutomorphicSeries_eq_zero_of_valence htheta (by norm_num) hval,
    iSector_finrank_eq_zero htheta]

assert_no_sorry halfWeight_valence_selects_principal_even_branch
assert_no_sorry threeHalfWeight_valence_selects_principal_odd_branch
assert_no_sorry halfWeight_negative_valence_finrank_agrees_with_negOneSector
assert_no_sorry threeHalfWeight_negative_valence_finrank_agrees_with_iSector

end

end MeyerProblem.Checks.AppendixAgreement
