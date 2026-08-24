import MeyerProblem.Series.BoundaryGrowth
import Mathlib.Util.AssertNoSorry

/-!
# Boundary-growth regression checks
-/

namespace MeyerProblem.Checks

noncomputable section

open MeyerProblem.ShiftedQSeries

example (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∑' n : ℕ, (n : ℝ) ^ k * Real.exp (-c * n) ≤
      Real.exp c * (Nat.factorial k : ℝ) / c ^ (k + 1) :=
  tsum_nat_pow_mul_exp_neg_le k hc

example (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∑' n : ℕ, ((n : ℝ) + 1) ^ k * Real.exp (-c * n) ≤
      (2 : ℝ) ^ k *
        (Real.exp c * (Nat.factorial k : ℝ) / c ^ (k + 1) + Real.exp c / c) :=
  tsum_nat_add_one_pow_mul_exp_neg_le k hc

example {a : ℕ → ℂ} (ha : PolynomialGrowth a) {theta : ℝ} (htheta : 0 ≤ theta) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ z : ℂ,
      0 < z.im → z.im ≤ 1 → ‖sum a theta z‖ ≤ C * z.im⁻¹ ^ N :=
  exists_norm_sum_le_inv_im_pow ha htheta

assert_no_sorry MeyerProblem.ShiftedQSeries.tsum_nat_pow_mul_exp_neg_le
assert_no_sorry MeyerProblem.ShiftedQSeries.tsum_nat_add_one_pow_mul_exp_neg_le
assert_no_sorry MeyerProblem.ShiftedQSeries.exists_norm_sum_le_inv_im_pow

end

end MeyerProblem.Checks
