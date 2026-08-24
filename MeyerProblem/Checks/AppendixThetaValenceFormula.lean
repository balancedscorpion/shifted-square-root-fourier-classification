import Mathlib.Util.AssertNoSorry
import MeyerProblem.Appendix.ThetaValenceFormula

/-!
# Independent theta valence formula regression checks

This check freezes the completed generalized argument-principle assembly, the exact global
theta valence formula, and its unconditional certificate, vanishing, and dimension corollaries.
-/

namespace MeyerProblem.Checks.AppendixThetaValenceFormula

open MeyerProblem.Appendix

/-! ## Residue/geometric principal-value comparison -/

#check ThetaBoundaryArgumentPrincipleData.hasCauchyPV_logDeriv
#check ThetaBoundaryArgumentPrincipleData.hasCauchyPV_residueMass
#check thetaValenceSum_eq_of_principalValue_eq
#check thetaActualValenceSum_eq_of_principalValues
#check thetaActualValenceSum_eq_of_boundaryData

assert_no_sorry MeyerProblem.Appendix.ThetaBoundaryArgumentPrincipleData.hasCauchyPV_logDeriv
assert_no_sorry MeyerProblem.Appendix.ThetaBoundaryArgumentPrincipleData.hasCauchyPV_residueMass
assert_no_sorry MeyerProblem.Appendix.thetaValenceSum_eq_of_principalValue_eq
assert_no_sorry MeyerProblem.Appendix.thetaActualValenceSum_eq_of_principalValues
assert_no_sorry MeyerProblem.Appendix.thetaActualValenceSum_eq_of_boundaryData

/-! ## Exact formula and unconditional certificates -/

#check thetaValenceFormula
#check hasThetaValenceEquality
#check hasNegativeThetaValenceEquality

assert_no_sorry MeyerProblem.Appendix.thetaValenceFormula
assert_no_sorry MeyerProblem.Appendix.hasThetaValenceEquality
assert_no_sorry MeyerProblem.Appendix.hasNegativeThetaValenceEquality

/-! ## Vanishing and dimension consequences -/

#check negativeAutomorphicSeries_eq_zero
#check finrank_negativeAutomorphicSeries_eq_zero
#check finrank_automorphicSeries_le_one

assert_no_sorry MeyerProblem.Appendix.negativeAutomorphicSeries_eq_zero
assert_no_sorry MeyerProblem.Appendix.finrank_negativeAutomorphicSeries_eq_zero
assert_no_sorry MeyerProblem.Appendix.finrank_automorphicSeries_le_one

#lint-* only docBlame in MeyerProblem.Appendix

end MeyerProblem.Checks.AppendixThetaValenceFormula
