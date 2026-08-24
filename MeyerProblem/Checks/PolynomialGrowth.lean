import MeyerProblem.PolynomialGrowth
import Mathlib.Util.AssertNoSorry

/-!
# Polynomial-growth regression checks
-/

namespace MeyerProblem.Checks

open Filter

example (a : ℕ → ℂ) :
    PolynomialGrowth a ↔
      ∃ N : ℕ, a =O[atTop] (fun n : ℕ ↦ ((n : ℝ) + 1) ^ N) :=
  polynomialGrowth_iff_bigO a

example (c : ℂ) : PolynomialGrowth (fun _ : ℕ => c) :=
  PolynomialGrowth.const c

example {a b : ℕ → ℂ} (ha : PolynomialGrowth a) (hb : PolynomialGrowth b) :
    PolynomialGrowth (fun n => a n * b n + a n - b n) := by
  simpa only [sub_eq_add_neg, add_assoc] using (ha.mul hb).add (ha.sub hb)

example (a b : PolynomialGrowthSequence) :
    PolynomialGrowth (((a + b : PolynomialGrowthSequence) : ℕ → ℂ)) :=
  (a + b).growth

assert_no_sorry MeyerProblem.PolynomialGrowth.add
assert_no_sorry MeyerProblem.polynomialGrowth_iff_bigO
assert_no_sorry MeyerProblem.PolynomialGrowth.smul
assert_no_sorry MeyerProblem.PolynomialGrowth.mul
assert_no_sorry MeyerProblem.PolynomialGrowth.of_eq_off_finite

end MeyerProblem.Checks
