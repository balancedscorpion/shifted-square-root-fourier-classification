import MeyerProblem.Atomic.TemperedGrowth
import Mathlib.Util.AssertNoSorry

/-!
# Reverse-growth and tempered-extension regression checks
-/

namespace MeyerProblem.Checks

noncomputable section

example (a : RawShiftedAtomicData (1 / 4 : ℝ)) (s : RootSign) (n : ℕ) :
    rawLocalAction (1 / 4 : ℝ) (by norm_num)
        (atomicTestBump (1 / 4 : ℝ) (by norm_num) s n) a =
      RawShiftedAtomicData.signedCoeff a s n := by
  rw [RawShiftedAtomicData.rawLocalAction_atomicTestBump]

example (a : ShiftedAtomicData (1 / 8 : ℝ)) :
    RawShiftedAtomicData.IsTemperedExtension (by norm_num)
      (ShiftedAtomicData.toRaw a)
      (ShiftedAtomicData.toTemperedDistribution (by norm_num) a) :=
  ShiftedAtomicData.toTemperedDistribution_isTemperedExtension (by norm_num) a

example (a : RawShiftedAtomicData (3 / 8 : ℝ)) :
    RawShiftedAtomicData.HasTemperedExtension (by norm_num) a ↔
      PolynomialGrowth a.1 ∧ PolynomialGrowth a.2 :=
  RawShiftedAtomicData.hasTemperedExtension_iff_polynomialGrowth (by norm_num) a

example (a : RawShiftedAtomicData (1 / 4 : ℝ)) :
    RawShiftedAtomicData.HasTemperedExtension (by norm_num) a ↔
      ∃ b : ShiftedAtomicData (1 / 4 : ℝ), ShiftedAtomicData.toRaw b = a :=
  RawShiftedAtomicData.hasTemperedExtension_iff_exists_shiftedAtomicData (by norm_num) a

example (u : ℕ → ℂ) :
    RawShiftedAtomicData.HasEvenTemperedExtension (theta := (1 / 4 : ℝ)) (by norm_num) u ↔
      PolynomialGrowth u :=
  RawShiftedAtomicData.hasEvenTemperedExtension_iff_polynomialGrowth (by norm_num) u

example (u : ℕ → ℂ) :
    RawShiftedAtomicData.HasOddTemperedExtension (theta := (1 / 4 : ℝ)) (by norm_num) u ↔
      PolynomialGrowth u :=
  RawShiftedAtomicData.hasOddTemperedExtension_iff_polynomialGrowth (by norm_num) u

assert_no_sorry MeyerProblem.atomicTestBump_toSchwartzMap
assert_no_sorry MeyerProblem.TemperedDistribution.exists_finset_schwartzSeminorm_bound
assert_no_sorry MeyerProblem.polynomialGrowth_atomicSchwartzBump_seminorm
assert_no_sorry MeyerProblem.polynomialGrowth_atomicSchwartzBump_finsetSup
assert_no_sorry MeyerProblem.RawShiftedAtomicData.rawLocalAction_atomicTestBump
assert_no_sorry MeyerProblem.RawShiftedAtomicData.IsTemperedExtension.apply_atomicSchwartzBump
assert_no_sorry MeyerProblem.RawShiftedAtomicData.IsTemperedExtension.polynomialGrowth_signedCoeff
assert_no_sorry MeyerProblem.ShiftedAtomicData.toTemperedDistribution_isTemperedExtension
assert_no_sorry MeyerProblem.RawShiftedAtomicData.hasTemperedExtension_iff_polynomialGrowth
assert_no_sorry MeyerProblem.RawShiftedAtomicData.hasTemperedExtension_iff_exists_shiftedAtomicData
assert_no_sorry MeyerProblem.RawShiftedAtomicData.hasEvenTemperedExtension_iff_polynomialGrowth
assert_no_sorry MeyerProblem.RawShiftedAtomicData.hasOddTemperedExtension_iff_polynomialGrowth

end

end MeyerProblem.Checks
