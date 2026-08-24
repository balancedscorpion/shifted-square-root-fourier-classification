import MeyerProblem.Atomic.ShiftedRoots
import MeyerProblem.PolynomialGrowth

/-!
# Polynomial growth along the shifted roots

This module supplies the reusable estimates needed when atomic coefficients are multiplied or
divided by `sqrt (n + theta)`.  The estimates are deliberately uniform in `n`; no asymptotic
notation is hidden in the statements.
-/

namespace MeyerProblem

noncomputable section

/-- The shifted radii, viewed as complex coefficients, have polynomial growth. -/
theorem polynomialGrowth_shiftedRadius {theta : ℝ} (htheta : 0 ≤ theta) :
    PolynomialGrowth (fun n : ℕ => (shiftedRadius theta n : ℂ)) := by
  refine PolynomialGrowth.of_bound (C := 1 + theta) (N := 1) (by linarith) ?_
  intro n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hbase : 1 ≤ (n : ℝ) + 1 := by linarith
  have hlinear : (n : ℝ) + theta ≤ (1 + theta) * ((n : ℝ) + 1) := by
    nlinarith [mul_nonneg htheta hn]
  have hone : 1 ≤ (1 + theta) * ((n : ℝ) + 1) := by
    nlinarith [mul_nonneg htheta hn]
  have hsquare :
      (n : ℝ) + theta ≤ ((1 + theta) * ((n : ℝ) + 1)) ^ 2 := by
    nlinarith [sq_nonneg ((1 + theta) * ((n : ℝ) + 1) - 1)]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (shiftedRadius_nonneg theta n)]
  simpa only [shiftedRadius, pow_one] using
    (Real.sqrt_le_iff.mpr ⟨by positivity, hsquare⟩)

/-- Reciprocals of the shifted radii are uniformly bounded when the shift is positive. -/
theorem polynomialGrowth_inv_shiftedRadius {theta : ℝ} (htheta : 0 < theta) :
    PolynomialGrowth (fun n : ℕ => ((shiftedRadius theta n : ℂ)⁻¹)) := by
  refine PolynomialGrowth.of_bound (C := (Real.sqrt theta)⁻¹) (N := 0)
    (inv_nonneg.2 (Real.sqrt_nonneg theta)) ?_
  intro n
  have hsqrt : Real.sqrt theta ≤ shiftedRadius theta n :=
    sqrt_theta_le_shiftedRadius htheta.le n
  have hpos : 0 < Real.sqrt theta := Real.sqrt_pos.2 htheta
  have hinv : (shiftedRadius theta n)⁻¹ ≤ (Real.sqrt theta)⁻¹ :=
    inv_anti₀ hpos hsqrt
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (shiftedRadius_nonneg theta n), pow_zero, mul_one]
  exact hinv

namespace PolynomialGrowth

/-- Multiplication by the shifted radius preserves polynomial growth. -/
theorem mul_shiftedRadius {theta : ℝ} (htheta : 0 ≤ theta) {a : ℕ → ℂ}
    (ha : PolynomialGrowth a) :
    PolynomialGrowth (fun n => a n * (shiftedRadius theta n : ℂ)) :=
  ha.mul (polynomialGrowth_shiftedRadius htheta)

/-- Division by the shifted radius preserves polynomial growth for positive shift. -/
theorem div_shiftedRadius {theta : ℝ} (htheta : 0 < theta) {a : ℕ → ℂ}
    (ha : PolynomialGrowth a) :
    PolynomialGrowth (fun n => a n / (shiftedRadius theta n : ℂ)) := by
  simpa only [div_eq_mul_inv] using ha.mul (polynomialGrowth_inv_shiftedRadius htheta)

end PolynomialGrowth

end

end MeyerProblem
