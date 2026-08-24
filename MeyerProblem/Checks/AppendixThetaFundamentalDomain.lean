import Mathlib.Util.AssertNoSorry
import MeyerProblem.Appendix.ThetaFundamentalDomain

/-! Regression checks for strict theta-domain uniqueness and volume transport. -/

namespace MeyerProblem.Checks.AppendixThetaFundamentalDomain

open Matrix Matrix.SpecialLinearGroup MeasureTheory Set
open scoped MatrixGroups Pointwise UpperHalfPlane
open MeyerProblem.Appendix

example : IsOpen thetaFundamentalDomainOpen :=
  isOpen_thetaFundamentalDomainOpen

example (gamma : SL(2, ℤ)) (hgamma : gamma ∈ ThetaGroup) (z : UpperHalfPlane)
    (hz : z ∈ thetaFundamentalDomainOpen)
    (hgz : gamma • z ∈ thetaFundamentalDomainOpen) :
    gamma = 1 ∨ gamma = -1 :=
  eq_one_or_neg_one_of_mem_thetaFundamentalDomainOpen gamma hgamma z hz hgz

example (gamma : SL(2, ℤ)) (hgamma : gamma ∈ ThetaGroup)
    (hcentral : gamma ≠ 1 ∧ gamma ≠ -1) :
    Disjoint thetaFundamentalDomainOpen (gamma • thetaFundamentalDomainOpen) :=
  thetaFundamentalDomainOpen_disjoint_smul gamma hgamma hcentral

example :
    volume thetaFundamentalDomain =
      ∫⁻ p in thetaFundamentalDomainPlanar, thetaHyperbolicDensity p :=
  volume_thetaFundamentalDomain_eq_planar_lintegral

example :
    volume thetaFundamentalDomain =
      ∫⁻ x : ℝ, ∫⁻ y : ℝ in thetaFundamentalDomainVerticalFiber x,
        thetaHyperbolicDensity (x, y) :=
  volume_thetaFundamentalDomain_eq_iterated_lintegral

assert_no_sorry MeyerProblem.Appendix.thetaFundamentalDomainOpen
assert_no_sorry MeyerProblem.Appendix.mem_thetaFundamentalDomainOpen
assert_no_sorry MeyerProblem.Appendix.isOpen_thetaFundamentalDomainOpen
assert_no_sorry MeyerProblem.Appendix.thetaFundamentalDomainOpen_subset_interior
assert_no_sorry MeyerProblem.Appendix.thetaGroup_bottomRow_abs_ne
assert_no_sorry MeyerProblem.Appendix.one_lt_normSq_denom_of_mem_thetaFundamentalDomainOpen
assert_no_sorry MeyerProblem.Appendix.T_not_mem_ThetaGroup
assert_no_sorry MeyerProblem.Appendix.T_inv_not_mem_ThetaGroup
assert_no_sorry MeyerProblem.Appendix.eq_one_or_neg_one_of_mem_thetaFundamentalDomainOpen
assert_no_sorry MeyerProblem.Appendix.thetaFundamentalDomainOpen_disjoint_smul
assert_no_sorry MeyerProblem.Appendix.thetaFundamentalDomainPlanar
assert_no_sorry MeyerProblem.Appendix.thetaFundamentalDomainPlanar_eq_image
assert_no_sorry MeyerProblem.Appendix.measurableSet_thetaFundamentalDomainPlanar
assert_no_sorry MeyerProblem.Appendix.thetaHyperbolicDensity
assert_no_sorry MeyerProblem.Appendix.measurable_thetaHyperbolicDensity
assert_no_sorry MeyerProblem.Appendix.volume_thetaFundamentalDomain_eq_planar_lintegral
assert_no_sorry MeyerProblem.Appendix.thetaFundamentalDomainVerticalFiber
assert_no_sorry MeyerProblem.Appendix.measurableSet_thetaFundamentalDomainVerticalFiber
assert_no_sorry MeyerProblem.Appendix.volume_thetaFundamentalDomain_eq_iterated_lintegral

#lint-* only docBlame in MeyerProblem.Appendix

end MeyerProblem.Checks.AppendixThetaFundamentalDomain
