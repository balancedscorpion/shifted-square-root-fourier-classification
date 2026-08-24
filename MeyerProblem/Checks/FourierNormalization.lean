import MeyerProblem.FourierNormalization
import Mathlib.Util.AssertNoSorry

/-!
# Fourier normalization regression checks
-/

namespace MeyerProblem.Checks

open scoped FourierTransform

example (x : ℝ) :
    temperedReflectionCLM (TemperedDistribution.delta x) = TemperedDistribution.delta (-x) := by
  simp

example (T : TemperedDistribution ℝ ℂ) : 𝓕 (𝓕 (𝓕 (𝓕 T))) = T :=
  fourier_pow_four T

assert_no_sorry MeyerProblem.schwartz_fourier_sq_eq_reflection
assert_no_sorry MeyerProblem.fourier_sq_eq_reflection
assert_no_sorry MeyerProblem.fourier_pow_four

end MeyerProblem.Checks
