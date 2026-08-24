import MeyerProblem.Atomic.Support
import Mathlib.Util.AssertNoSorry

/-!
# Atomic coefficient-recovery and support regression checks
-/

namespace MeyerProblem.Checks

noncomputable section

example (a : ShiftedAtomicData (1 / 4 : ℝ)) (s : RootSign) (n : ℕ) :
    ShiftedAtomicData.toTemperedDistribution (by norm_num) a
        (atomicSchwartzBump (1 / 4 : ℝ) (by norm_num) s n) =
      ShiftedAtomicData.coefficient a s n := by
  rw [ShiftedAtomicData.toTemperedDistribution_atomicSchwartzBump]

example (a : ShiftedAtomicData (3 / 8 : ℝ)) :
    Distribution.dsupport
        (ShiftedAtomicData.toTemperedDistribution (by norm_num) a) =
      ShiftedAtomicData.nonzeroAtomSet a :=
  ShiftedAtomicData.dsupport_toTemperedDistribution_eq_nonzeroAtomSet (by norm_num) a

example : Function.Injective
    (ShiftedAtomicData.toTemperedDistribution (by norm_num) :
      ShiftedAtomicData (1 / 8 : ℝ) → TemperedDistribution ℝ ℂ) :=
  ShiftedAtomicData.toTemperedDistribution_injective (by norm_num)

assert_no_sorry MeyerProblem.ShiftedAtomicData.toTemperedDistribution_atomicSchwartzBump
assert_no_sorry MeyerProblem.ShiftedAtomicData.toTemperedDistribution_apply_eq_coefficient_mul
assert_no_sorry MeyerProblem.ShiftedAtomicData.isVanishingOn_compl_shiftedRootSet
assert_no_sorry MeyerProblem.ShiftedAtomicData.dsupport_toTemperedDistribution_subset
assert_no_sorry MeyerProblem.ShiftedAtomicData.signedShiftedRadius_mem_dsupport_of_coefficient_ne_zero
assert_no_sorry MeyerProblem.ShiftedAtomicData.nonzeroAtomSet_subset_dsupport
assert_no_sorry MeyerProblem.ShiftedAtomicData.dsupport_toTemperedDistribution_eq_nonzeroAtomSet
assert_no_sorry MeyerProblem.ShiftedAtomicData.nonzeroAtomSet_isClosed
assert_no_sorry MeyerProblem.ShiftedAtomicData.toTemperedDistribution_injective
assert_no_sorry MeyerProblem.EvenAtomicData.toTemperedDistribution_injective
assert_no_sorry MeyerProblem.OddAtomicData.toTemperedDistribution_injective

end

end MeyerProblem.Checks
