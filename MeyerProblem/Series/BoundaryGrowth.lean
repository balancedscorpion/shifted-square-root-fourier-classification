import MeyerProblem.Series.ShiftedQSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SumIntegralExpDecay

/-!
# Boundary growth of polynomial-coefficient q-series

This file turns polynomial coefficient bounds into a quantitative power bound as the imaginary
part approaches zero.  The estimate is used in the half-cusp analysis of the weight-zero quotient.
-/

namespace MeyerProblem

noncomputable section

open Complex Filter Set
open scoped Manifold Nat Real

namespace ShiftedQSeries

/-- The infinite polynomial-exponential sum satisfies the same gamma-integral bound as its finite
partial sums. -/
theorem tsum_nat_pow_mul_exp_neg_le (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∑' n : ℕ, (n : ℝ) ^ k * Real.exp (-c * n) ≤
      Real.exp c * k ! / c ^ (k + 1) := by
  apply Real.tsum_le_of_sum_range_le
  · intro n
    positivity
  · intro M
    calc
      ∑ n ∈ Finset.range M, (n : ℝ) ^ k * Real.exp (-c * n) ≤
          ∑ n ∈ Finset.Iic M, (n : ℝ) ^ k * Real.exp (-c * n) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          simp only [Finset.mem_range, Finset.mem_Iic] at hn ⊢
          omega
        · intro n _ _
          positivity
      _ ≤ Real.exp c * k ! / c ^ (k + 1) := by
        simpa only [neg_mul] using sum_Iic_pow_mul_exp_neg_le (k := k) (M := M) hc

/-- A shifted natural power has the same inverse-power bound, with a harmless explicit factor. -/
theorem tsum_nat_add_one_pow_mul_exp_neg_le (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∑' n : ℕ, ((n : ℝ) + 1) ^ k * Real.exp (-c * n) ≤
      (2 : ℝ) ^ k *
        (Real.exp c * k ! / c ^ (k + 1) + Real.exp c / c) := by
  let fk : ℕ → ℝ := fun n ↦ (n : ℝ) ^ k * Real.exp (-c * n)
  let f0 : ℕ → ℝ := fun n ↦ Real.exp (-c * n)
  let g : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ k * (fk n + f0 n)
  have hfk : Summable fk := by
    simpa only [fk] using Real.summable_pow_mul_exp_neg_nat_mul k hc
  have hf0 : Summable f0 := by
    simpa only [f0, pow_zero, one_mul] using
      Real.summable_pow_mul_exp_neg_nat_mul 0 hc
  have hg : Summable g := by
    simpa only [g, Pi.add_apply, mul_add] using (hfk.add hf0).mul_left ((2 : ℝ) ^ k)
  have hleft : Summable
      (fun n : ℕ ↦ ((n : ℝ) + 1) ^ k * Real.exp (-c * n)) :=
    summable_nat_add_one_pow_mul_exp_neg_nat_mul k hc
  have hpoint : ∀ n : ℕ,
      ((n : ℝ) + 1) ^ k * Real.exp (-c * n) ≤ g n := by
    intro n
    have hadd := add_pow_le (Nat.cast_nonneg n) (zero_le_one : (0 : ℝ) ≤ 1) k
    have htwo : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k := by
      exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)
    have hpoly : ((n : ℝ) + 1) ^ k ≤
        (2 : ℝ) ^ k * ((n : ℝ) ^ k + 1) := by
      calc
        ((n : ℝ) + 1) ^ k ≤
            (2 : ℝ) ^ (k - 1) * ((n : ℝ) ^ k + (1 : ℝ) ^ k) := hadd
        _ ≤ (2 : ℝ) ^ k * ((n : ℝ) ^ k + (1 : ℝ) ^ k) := by
          exact mul_le_mul_of_nonneg_right htwo (by positivity)
        _ = (2 : ℝ) ^ k * ((n : ℝ) ^ k + 1) := by rw [one_pow]
    unfold g fk f0
    calc
      ((n : ℝ) + 1) ^ k * Real.exp (-c * n) ≤
          ((2 : ℝ) ^ k * ((n : ℝ) ^ k + 1)) * Real.exp (-c * n) := by
        exact mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
      _ = (2 : ℝ) ^ k *
          ((n : ℝ) ^ k * Real.exp (-c * n) + Real.exp (-c * n)) := by ring
  calc
    ∑' n : ℕ, ((n : ℝ) + 1) ^ k * Real.exp (-c * n) ≤ ∑' n, g n :=
      hleft.tsum_le_tsum hpoint hg
    _ = (2 : ℝ) ^ k * (∑' n, fk n + ∑' n, f0 n) := by
      rw [show g = fun n ↦ (2 : ℝ) ^ k * (fk n + f0 n) by rfl,
        tsum_mul_left, hfk.tsum_add hf0]
    _ ≤ (2 : ℝ) ^ k *
        (Real.exp c * k ! / c ^ (k + 1) + Real.exp c / c) := by
      gcongr
      · exact tsum_nat_pow_mul_exp_neg_le k hc
      · have h0 := tsum_nat_pow_mul_exp_neg_le 0 hc
        norm_num at h0
        simpa only [f0, neg_mul] using h0

/-- Polynomial coefficients give a uniform inverse-power bound as the imaginary part approaches
the real axis. -/
theorem exists_norm_sum_le_inv_im_pow {a : ℕ → ℂ} (ha : PolynomialGrowth a)
    {theta : ℝ} (htheta : 0 ≤ theta) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ z : ℂ,
      0 < z.im → z.im ≤ 1 →
        ‖sum a theta z‖ ≤ C * z.im⁻¹ ^ N := by
  rcases ha with ⟨C₀, hC₀, N, ha⟩
  let C : ℝ :=
    C₀ * (2 : ℝ) ^ N * Real.exp 1 * ((N ! : ℕ) + 1)
  refine ⟨C, by positivity, N + 1, ?_⟩
  intro z hz hzOne
  let y : ℝ := z.im
  have hy : 0 < y := hz
  have hyOne : y ≤ 1 := hzOne
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by
    nlinarith [Real.pi_gt_three]
  have hterm (n : ℕ) :
      ‖term a theta n z‖ ≤
        C₀ * (((n : ℝ) + 1) ^ N * Real.exp (-y * n)) := by
    rw [norm_term]
    have hnθ : 0 ≤ (n : ℝ) + theta :=
      add_nonneg (Nat.cast_nonneg n) htheta
    have hA : 0 ≤ ((n : ℝ) + theta) * y := mul_nonneg hnθ hy.le
    have hexponent :
        -2 * Real.pi * ((n : ℝ) + theta) * z.im ≤ -y * n := by
      have hfirst : (n : ℝ) * y ≤ ((n : ℝ) + theta) * y :=
        mul_le_mul_of_nonneg_right (by linarith) hy.le
      have hsecond : ((n : ℝ) + theta) * y ≤
          (2 * Real.pi) * (((n : ℝ) + theta) * y) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hpi hA
      have htotal := hfirst.trans hsecond
      calc
        -2 * Real.pi * ((n : ℝ) + theta) * z.im =
            -((2 * Real.pi) * (((n : ℝ) + theta) * y)) := by
              simp only [y]
              ring
        _ ≤ -((n : ℝ) * y) := neg_le_neg htotal
        _ = -y * n := by ring
    calc
      ‖a n‖ * Real.exp (-2 * Real.pi * ((n : ℝ) + theta) * z.im) ≤
          (C₀ * ((n : ℝ) + 1) ^ N) *
            Real.exp (-2 * Real.pi * ((n : ℝ) + theta) * z.im) := by
        exact mul_le_mul_of_nonneg_right (ha n) (Real.exp_nonneg _)
      _ ≤ (C₀ * ((n : ℝ) + 1) ^ N) * Real.exp (-y * n) := by
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) (by positivity)
      _ = C₀ * (((n : ℝ) + 1) ^ N * Real.exp (-y * n)) := by ring
  have hsumTerms := summable_term
    (show PolynomialGrowth a from ⟨C₀, hC₀, N, ha⟩) htheta hz
  have hmajor : Summable
      (fun n : ℕ ↦ C₀ * (((n : ℝ) + 1) ^ N * Real.exp (-y * n))) :=
    (summable_nat_add_one_pow_mul_exp_neg_nat_mul N hy).mul_left C₀
  have hraw : ‖sum a theta z‖ ≤
      C₀ * ((2 : ℝ) ^ N *
        (Real.exp y * N ! / y ^ (N + 1) + Real.exp y / y)) := by
    calc
      ‖sum a theta z‖ ≤ ∑' n : ℕ, ‖term a theta n z‖ :=
        norm_tsum_le_tsum_norm hsumTerms.norm
      _ ≤ ∑' n : ℕ, C₀ * (((n : ℝ) + 1) ^ N * Real.exp (-y * n)) :=
        hsumTerms.norm.tsum_le_tsum hterm hmajor
      _ = C₀ * ∑' n : ℕ, ((n : ℝ) + 1) ^ N * Real.exp (-y * n) := by
        rw [tsum_mul_left]
      _ ≤ C₀ * ((2 : ℝ) ^ N *
          (Real.exp y * N ! / y ^ (N + 1) + Real.exp y / y)) := by
        gcongr
        exact tsum_nat_add_one_pow_mul_exp_neg_le N hy
  have hyInv : (1 : ℝ) ≤ y⁻¹ := by
    rw [← one_div, le_div_iff₀ hy]
    simpa only [one_mul] using hyOne
  have hInvLe : y⁻¹ ≤ y⁻¹ ^ (N + 1) := by
    calc
      y⁻¹ = y⁻¹ * 1 := by ring
      _ ≤ y⁻¹ * y⁻¹ ^ N := by
        exact mul_le_mul_of_nonneg_left (one_le_pow₀ hyInv) (inv_nonneg.mpr hy.le)
      _ = y⁻¹ ^ (N + 1) := by rw [pow_succ]; ring
  have hExp : Real.exp y ≤ Real.exp 1 := Real.exp_le_exp.mpr hyOne
  calc
    ‖sum a theta z‖ ≤
        C₀ * ((2 : ℝ) ^ N *
          (Real.exp y * N ! / y ^ (N + 1) + Real.exp y / y)) := hraw
    _ ≤ C₀ * ((2 : ℝ) ^ N *
        (Real.exp 1 * N ! * y⁻¹ ^ (N + 1) +
          Real.exp 1 * y⁻¹ ^ (N + 1))) := by
      gcongr
      · rw [div_eq_mul_inv, inv_pow]
        gcongr
      · rw [div_eq_mul_inv]
        exact mul_le_mul hExp hInvLe (inv_nonneg.mpr hy.le) (Real.exp_nonneg _)
    _ = C * y⁻¹ ^ (N + 1) := by
      simp only [C]
      ring
    _ = C * z.im⁻¹ ^ (N + 1) := rfl

end ShiftedQSeries

end

end MeyerProblem
