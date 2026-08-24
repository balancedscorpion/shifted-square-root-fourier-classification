import MeyerProblem.Atomic.ShiftedRoots
import Mathlib.Util.AssertNoSorry

/-!
# Shifted-root geometry regression checks
-/

namespace MeyerProblem.Checks

example : shiftedRadius (1 / 8 : ℝ) 0 ^ 2 = 1 / 8 := by
  simpa using shiftedRadius_sq (show (0 : ℝ) ≤ 1 / 8 by norm_num) 0

example : 0 < shiftedRootSeparationConstant (3 / 8 : ℝ) := by
  exact shiftedRootSeparationConstant_pos (by norm_num)

example (s : RootSign) (n : ℕ) :
    shiftedRootSet (1 / 4 : ℝ) ∩
        Metric.ball (signedShiftedRadius (1 / 4 : ℝ) s n)
          (shiftedRootIsolationRadius (1 / 4 : ℝ)
            (signedShiftedRadius (1 / 4 : ℝ) s n)) =
      {signedShiftedRadius (1 / 4 : ℝ) s n} := by
  apply shiftedRootSet_inter_isolatingBall (by norm_num)
  simp

example {K : Set ℝ} (hK : IsCompact K) :
    (K ∩ shiftedRootSet (3 / 8 : ℝ)).Finite :=
  compact_inter_shiftedRootSet_finite (by norm_num) hK

assert_no_sorry MeyerProblem.shiftedRoot_gap_lower_bound
assert_no_sorry MeyerProblem.shiftedRootSet_inter_isolatingBall
assert_no_sorry MeyerProblem.shiftedRootSet_inter_compact_finite
assert_no_sorry MeyerProblem.shiftedRootSet_isClosed

end MeyerProblem.Checks
