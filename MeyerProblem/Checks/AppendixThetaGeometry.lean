import Mathlib.Util.AssertNoSorry
import MeyerProblem.Appendix.ThetaGeometry

/-! Regression checks for the unconditional theta-group geometry. -/

namespace MeyerProblem.Checks.AppendixThetaGeometry

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups UpperHalfPlane
open MeyerProblem.Appendix

example (gamma : SL(2, ℤ)) :
    ∃ r : Fin 3, ∃ h : SL(2, ℤ), h ∈ ThetaGroup ∧
      gamma = thetaRightCosetRepresentative r * h :=
  exists_thetaRightCosetRepresentative gamma

example (gamma : SL(2, ℤ)) :
    ∃ r : Fin 3, ∃ h : SL(2, ℤ), h ∈ ThetaGroup ∧
      gamma = h * (thetaRightCosetRepresentative r)⁻¹ :=
  exists_thetaLeftCosetRepresentative gamma

example (c : OnePoint ℚ) :
    ThetaCuspEquivalent (OnePoint.infty : OnePoint ℚ) c ∨
      ThetaCuspEquivalent (↑(1 : ℚ) : OnePoint ℚ) c :=
  thetaCusp_equivalent_infty_or_one c

example : ¬ ThetaCuspEquivalent (OnePoint.infty : OnePoint ℚ)
    (↑(1 : ℚ) : OnePoint ℚ) :=
  not_ThetaCuspEquivalent_infty_one

example (z : UpperHalfPlane) :
    ∃ gamma : SL(2, ℤ), gamma ∈ ThetaGroup ∧
      gamma • z ∈ thetaFundamentalDomain :=
  exists_ThetaGroup_smul_mem_thetaFundamentalDomain z

example : thetaFundamentalDomainHyperbolicArea = Real.pi :=
  thetaFundamentalDomainHyperbolicArea_eq_pi

assert_no_sorry MeyerProblem.Appendix.ThetaGroup.induction_on
assert_no_sorry MeyerProblem.Appendix.thetaRightCosetRepresentative
assert_no_sorry MeyerProblem.Appendix.thetaRightCosetRepresentative_zero
assert_no_sorry MeyerProblem.Appendix.thetaRightCosetRepresentative_one
assert_no_sorry MeyerProblem.Appendix.thetaRightCosetRepresentative_two
assert_no_sorry MeyerProblem.Appendix.thetaTSTCorrection
assert_no_sorry MeyerProblem.Appendix.thetaTSTCorrection_mem
assert_no_sorry MeyerProblem.Appendix.T_mul_S_mul_T
assert_no_sorry MeyerProblem.Appendix.exists_thetaRightCosetRepresentative
assert_no_sorry MeyerProblem.Appendix.exists_thetaLeftCosetRepresentative
assert_no_sorry MeyerProblem.Appendix.thetaReductionModTwo
assert_no_sorry MeyerProblem.Appendix.thetaReductionModTwo_S_sq
assert_no_sorry MeyerProblem.Appendix.thetaReductionModTwo_S_inv
assert_no_sorry MeyerProblem.Appendix.thetaReductionModTwo_T_sq
assert_no_sorry MeyerProblem.Appendix.thetaParitySubgroup
assert_no_sorry MeyerProblem.Appendix.mem_thetaParitySubgroup
assert_no_sorry MeyerProblem.Appendix.ThetaGroup_le_thetaParitySubgroup
assert_no_sorry MeyerProblem.Appendix.ThetaCuspEquivalent
assert_no_sorry MeyerProblem.Appendix.ThetaCuspEquivalent.refl
assert_no_sorry MeyerProblem.Appendix.ThetaCuspEquivalent.symm
assert_no_sorry MeyerProblem.Appendix.ThetaCuspEquivalent.trans
assert_no_sorry MeyerProblem.Appendix.theta_T_inv_smul_infty
assert_no_sorry MeyerProblem.Appendix.theta_ST_inv_smul_infty
assert_no_sorry MeyerProblem.Appendix.theta_T_neg_two_smul_one
assert_no_sorry MeyerProblem.Appendix.thetaCusp_equivalent_infty_or_one
assert_no_sorry MeyerProblem.Appendix.not_ThetaCuspEquivalent_infty_one
assert_no_sorry MeyerProblem.Appendix.thetaBottomRows
assert_no_sorry MeyerProblem.Appendix.thetaBottomRows_nonempty
assert_no_sorry MeyerProblem.Appendix.thetaBottomRows_coprime
assert_no_sorry MeyerProblem.Appendix.exists_max_im_ThetaGroup
assert_no_sorry MeyerProblem.Appendix.exists_even_translate_abs_le_one
assert_no_sorry MeyerProblem.Appendix.exists_ThetaGroup_smul_mem_thetaFundamentalDomain
assert_no_sorry MeyerProblem.Appendix.thetaFundamentalDomainHyperbolicArea
assert_no_sorry MeyerProblem.Appendix.thetaFundamentalDomainHyperbolicArea_eq_pi

end MeyerProblem.Checks.AppendixThetaGeometry
