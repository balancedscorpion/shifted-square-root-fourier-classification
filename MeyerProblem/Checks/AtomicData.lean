import MeyerProblem.Atomic.Data
import Mathlib.Util.AssertNoSorry

/-!
# Atomic coefficient-data regression checks
-/

namespace MeyerProblem.Checks

example {θ : ℝ} (a : EvenAtomicData θ) :
    ShiftedAtomicData.reflect (ShiftedAtomicData.ofEven a) = ShiftedAtomicData.ofEven a := by
  simp

example {θ : ℝ} (a : OddAtomicData θ) :
    ShiftedAtomicData.reflect (ShiftedAtomicData.ofOdd a) = -(ShiftedAtomicData.ofOdd a) := by
  simp

example {θ : ℝ} (a : ShiftedAtomicData θ) :
    ShiftedAtomicData.reflect (ShiftedAtomicData.reflect a) = a := by
  simp

assert_no_sorry MeyerProblem.ShiftedAtomicData.reflect_involutive
assert_no_sorry MeyerProblem.ShiftedAtomicData.reflect_ofEven
assert_no_sorry MeyerProblem.ShiftedAtomicData.reflect_ofOdd

end MeyerProblem.Checks
