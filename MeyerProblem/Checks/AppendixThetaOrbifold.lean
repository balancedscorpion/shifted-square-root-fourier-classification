import Mathlib.Util.AssertNoSorry
import MeyerProblem.Appendix.ThetaOrbifold

/-! Regression checks for the projective theta presentation and elliptic stabilizer. -/

namespace MeyerProblem.Checks.AppendixThetaOrbifold

open Equiv Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups UpperHalfPlane
open MeyerProblem.Appendix

example :
    Nonempty
      (ThetaGroup ⧸ thetaProjectiveActionHom.ker ≃*
        ThetaProjectiveFreeProduct) :=
  ⟨thetaCentralQuotientFreeProductEquiv⟩

example (z : UpperHalfPlane) (hz : z ∈ thetaFundamentalDomainOpen) :
    MulAction.stabilizer thetaProjectiveGroup z = ⊥ :=
  thetaProjective_stabilizer_eq_bot_of_mem_thetaFundamentalDomainOpen z hz

example :
    Nat.card (MulAction.stabilizer thetaProjectiveGroup UpperHalfPlane.I) = 2 :=
  natCard_thetaProjective_stabilizer_I

example :
    (Nat.card (MulAction.stabilizer thetaProjectiveGroup UpperHalfPlane.I) : ℝ)⁻¹ =
      (1 : ℝ) / 2 :=
  thetaElliptic_orbifold_weight_eq_half

assert_no_sorry MeyerProblem.Appendix.thetaProjective_pingPong
assert_no_sorry MeyerProblem.Appendix.thetaProjectiveLift_injective
assert_no_sorry MeyerProblem.Appendix.thetaProjectiveLift_range_eq_thetaProjectiveGroup
assert_no_sorry MeyerProblem.Appendix.thetaProjectiveFreeProductEquiv
assert_no_sorry MeyerProblem.Appendix.thetaProjectiveReducedWordEquiv
assert_no_sorry MeyerProblem.Appendix.thetaActionHom_eq_one_iff_of_mem_ThetaGroup
assert_no_sorry MeyerProblem.Appendix.mem_thetaProjectiveActionHom_ker_iff
assert_no_sorry MeyerProblem.Appendix.thetaCentralQuotientFreeProductEquiv
assert_no_sorry MeyerProblem.Appendix.thetaMatrix_stabilizer_I_eq_zpowers
assert_no_sorry
  MeyerProblem.Appendix.thetaProjective_stabilizer_eq_bot_of_mem_thetaFundamentalDomainOpen
assert_no_sorry MeyerProblem.Appendix.thetaProjective_stabilizer_I_eq_zpowers
assert_no_sorry MeyerProblem.Appendix.orderOf_thetaSProjectiveElement
assert_no_sorry MeyerProblem.Appendix.natCard_thetaProjective_stabilizer_I
assert_no_sorry MeyerProblem.Appendix.thetaElliptic_orbifold_weight_eq_half
assert_no_sorry MeyerProblem.Appendix.thetaElliptic_multiplicity_div_stabilizer_card

end MeyerProblem.Checks.AppendixThetaOrbifold
