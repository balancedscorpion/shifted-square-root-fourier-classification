import Mathlib.Util.AssertNoSorry
import MeyerProblem.Appendix.AreaNormalization

/-! Regression checks for exact invariant-volume normalization of the theta region. -/

namespace MeyerProblem.Checks.AppendixAreaNormalization

open MeasureTheory Set
open scoped ENNReal UpperHalfPlane
open MeyerProblem.Appendix

example :
    volume thetaFundamentalDomain = ENNReal.ofReal Real.pi :=
  volume_thetaFundamentalDomain_eq_ofReal_pi

example :
    (∫⁻ x : ℝ, ∫⁻ y : ℝ in thetaFundamentalDomainVerticalFiber x,
        thetaHyperbolicDensity (x, y)) = ENNReal.ofReal Real.pi := by
  rw [thetaFundamentalDomain_iterated_lintegral_eq_semicircle]
  exact lintegral_semicircle_inv_eq_ofReal_pi

assert_no_sorry MeyerProblem.Appendix.thetaFundamentalDomainVerticalFiber_eq_Ici
assert_no_sorry MeyerProblem.Appendix.thetaHyperbolicDensity_eq_ofReal_rpow
assert_no_sorry MeyerProblem.Appendix.lintegral_thetaHyperbolicDensity_verticalFiber
assert_no_sorry MeyerProblem.Appendix.thetaFundamentalDomainVerticalFiber_eq_empty
assert_no_sorry MeyerProblem.Appendix.thetaFundamentalDomain_iterated_lintegral_eq_semicircle
assert_no_sorry MeyerProblem.Appendix.lintegral_semicircle_inv_eq_ofReal_pi
assert_no_sorry MeyerProblem.Appendix.volume_thetaFundamentalDomain_eq_ofReal_pi

#lint-* only docBlame in MeyerProblem.Appendix

end MeyerProblem.Checks.AppendixAreaNormalization
