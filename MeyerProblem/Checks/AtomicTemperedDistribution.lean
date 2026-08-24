import MeyerProblem.Atomic.TemperedDistribution
import Mathlib.Util.AssertNoSorry

/-!
# Shifted atomic tempered-distribution regression checks
-/

namespace MeyerProblem.Checks

noncomputable section

example {a : ℕ → ℂ} (ha : PolynomialGrowth a) (s : RootSign)
    (phi : SchwartzMap ℝ ℂ) :
    Summable (fun n => a n *
      phi (signedShiftedRadius (1 / 8 : ℝ) s n)) :=
  summable_poly_mul_schwartz_eval (by norm_num) ha s phi

example (a : ShiftedAtomicData (3 / 8 : ℝ)) (phi : SchwartzMap ℝ ℂ) :
    ShiftedAtomicData.toTemperedDistribution (by norm_num) a phi =
      (∑' n, a.1.val n * phi (shiftedRadius (3 / 8 : ℝ) n)) +
        ∑' n, a.2.val n * phi (-shiftedRadius (3 / 8 : ℝ) n) := by
  rw [ShiftedAtomicData.toTemperedDistribution_apply]

example (a : EvenAtomicData (1 / 4 : ℝ)) :
    temperedReflectionCLM
        (EvenAtomicData.toTemperedDistribution (by norm_num) a) =
      EvenAtomicData.toTemperedDistribution (by norm_num) a := by
  rw [EvenAtomicData.temperedReflection_toTemperedDistribution]

example (a : OddAtomicData (1 / 4 : ℝ)) :
    temperedReflectionCLM
        (OddAtomicData.toTemperedDistribution (by norm_num) a) =
      -(OddAtomicData.toTemperedDistribution (by norm_num) a) := by
  rw [OddAtomicData.temperedReflection_toTemperedDistribution]

assert_no_sorry MeyerProblem.summable_poly_mul_schwartz_eval
assert_no_sorry MeyerProblem.signedAtomicPairing_norm_le_of_bound
assert_no_sorry MeyerProblem.ShiftedAtomicData.toTemperedDistribution
assert_no_sorry MeyerProblem.ShiftedAtomicData.temperedReflection_toTemperedDistribution
assert_no_sorry MeyerProblem.EvenAtomicData.toTemperedDistribution_apply
assert_no_sorry MeyerProblem.OddAtomicData.toTemperedDistribution_apply

end


end MeyerProblem.Checks
