import MeyerProblem.Atomic.LocalAction
import Mathlib.Util.AssertNoSorry

/-!
# Unrestricted local-action regression checks
-/

namespace MeyerProblem.Checks

noncomputable section

example (a : RawShiftedAtomicData (1 / 4 : ℝ)) (s : RootSign)
    (phi : ShiftedAtomicTestFunction) :
    (Function.support (rawSignedLocalSummand a s phi)).Finite :=
  rawSignedLocalSummand_support_finite (by norm_num) a s phi

example (a : RawShiftedAtomicData (1 / 8 : ℝ))
    (phi : ShiftedAtomicTestFunction) :
    rawLocalAction (1 / 8 : ℝ) (by norm_num) phi a = rawLocalPairing a phi :=
  rfl

example (u : ℕ → ℂ) (phi : ShiftedAtomicTestFunction) :
    rawLocalPairing
        (RawShiftedAtomicData.ofEven u : RawShiftedAtomicData (3 / 8 : ℝ))
        (ShiftedAtomicTestFunction.reflect phi) =
      rawLocalPairing
        (RawShiftedAtomicData.ofEven u : RawShiftedAtomicData (3 / 8 : ℝ)) phi := by
  exact rawLocalPairing_ofEven_reflect (theta := (3 / 8 : ℝ)) u phi

example (a : RawShiftedAtomicData (1 / 4 : ℝ))
    (phi : ShiftedAtomicTestFunction) :
    rawLocalPairing (RawShiftedAtomicData.reflect a) phi =
      rawLocalPairing a (ShiftedAtomicTestFunction.reflect phi) :=
  rawLocalPairing_reflect_data a phi

assert_no_sorry MeyerProblem.signedTestEvaluation_support_finite
assert_no_sorry MeyerProblem.coefficient_mul_signedTestEvaluation_support_finite
assert_no_sorry MeyerProblem.rawSignedLocalSummand_support_finite
assert_no_sorry MeyerProblem.rawSignedLocalPairing_evaluation
assert_no_sorry MeyerProblem.rawLocalPairing_evaluation
assert_no_sorry MeyerProblem.rawSignedLocalPairing_eq_sum
assert_no_sorry MeyerProblem.rawLocalPairing_add_data
assert_no_sorry MeyerProblem.rawLocalPairing_smul_data
assert_no_sorry MeyerProblem.rawLocalAction
assert_no_sorry MeyerProblem.rawLocalPairing_add_test
assert_no_sorry MeyerProblem.rawLocalPairing_smul_test
assert_no_sorry MeyerProblem.rawLocalTestLinearMap
assert_no_sorry MeyerProblem.rawLocalPairing_reflect_data
assert_no_sorry MeyerProblem.rawLocalPairing_ofEven_reflect
assert_no_sorry MeyerProblem.rawLocalPairing_ofOdd_reflect
assert_no_sorry MeyerProblem.rawLocalPairing_ofEven
assert_no_sorry MeyerProblem.rawLocalPairing_ofOdd
assert_no_sorry MeyerProblem.rawLocalPairing_congr_coeff
assert_no_sorry MeyerProblem.rawLocalPairing_congr_test
assert_no_sorry MeyerProblem.rawLocalAction_eq_of_test_eqOn
assert_no_sorry MeyerProblem.rawLocalTestLinearMap_eq_of_coeff_eq

end

end MeyerProblem.Checks
