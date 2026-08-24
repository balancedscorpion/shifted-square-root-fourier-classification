import MeyerProblem.Atomic.Bump
import Mathlib.Util.AssertNoSorry

/-!
# Quantitative atomic-bump regression checks
-/

namespace MeyerProblem.Checks

example (s : RootSign) (n : ℕ) :
    atomicSchwartzBump (1 / 8 : ℝ) (by norm_num) s n
        (signedShiftedRadius (1 / 8 : ℝ) s n) = 1 := by
  exact atomicSchwartzBump_center (by norm_num) s n

example {s t : RootSign} {n m : ℕ} (hne : (s, n) ≠ (t, m)) :
    atomicSchwartzBump (3 / 8 : ℝ) (by norm_num) s n
        (signedShiftedRadius (3 / 8 : ℝ) t m) = 0 := by
  exact atomicSchwartzBump_other_root (by norm_num) hne

example (s : RootSign) (n k q : ℕ) :
    SchwartzMap.seminorm ℝ k q
        (atomicSchwartzBump (1 / 4 : ℝ) (by norm_num) s n) ≤
      (shiftedRootSeparationConstant (1 / 4 : ℝ))⁻¹ ^ q *
        atomicBumpDerivativeConstant q *
          (1 + |atomicBumpCenter (1 / 4 : ℝ) s n|) ^ (k + q) :=
  atomicSchwartzBump_seminorm_le_polynomial (by norm_num) s n k q

assert_no_sorry MeyerProblem.atomicSchwartzBump_center
assert_no_sorry MeyerProblem.atomicSchwartzBump_other_root
assert_no_sorry MeyerProblem.iteratedDeriv_atomicBumpReal
assert_no_sorry MeyerProblem.atomicSchwartzBump_seminorm_le_polynomial

end MeyerProblem.Checks
