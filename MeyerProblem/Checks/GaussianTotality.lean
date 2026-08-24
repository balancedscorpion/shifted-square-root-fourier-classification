import MeyerProblem.Gaussian.Totality
import Mathlib.Util.AssertNoSorry

/-!
# Gaussian totality regression checks

These checks pin the Schwartz-topology scale-differentiation and density bridges, together with
the final even and odd tempered-distribution totality statements.
-/

namespace MeyerProblem.Checks

noncomputable section

open MeyerProblem.Gaussian

example (T : TemperedDistribution ℝ ℂ) (P : Polynomial ℂ) (a : ℝ) (ha : 0 < a) :
    HasDerivAt (scalePairingExtension T P)
      (-T (polynomialGaussian (Polynomial.X ^ 2 * P) (a : ℂ) (by simpa using ha))) a :=
  hasDerivAt_scalePairingExtension T P a ha

example : Dense (polynomialGaussianSpan : Set (SchwartzMap ℝ ℂ)) :=
  dense_polynomialGaussianSpan

example (T : TemperedDistribution ℝ ℂ) (hEven : temperedReflectionCLM T = T)
    (hT : ∀ a : ℝ, ∀ ha : 0 < a, T (realGaussian a ha) = 0) : T = 0 :=
  evenGaussian_totality T hEven hT

example (T : TemperedDistribution ℝ ℂ) (hOdd : temperedReflectionCLM T = -T)
    (hT : ∀ a : ℝ, ∀ ha : 0 < a, T (monomialGaussian 1 a ha) = 0) : T = 0 :=
  oddGaussian_totality T hOdd hT

assert_no_sorry MeyerProblem.Gaussian.hasDerivAt_scalePairingExtension
assert_no_sorry MeyerProblem.Gaussian.annihilates_mul_X_sq_of_annihilates
assert_no_sorry MeyerProblem.Gaussian.annihilates_even_monomialGaussians
assert_no_sorry MeyerProblem.Gaussian.annihilates_odd_monomialGaussians
assert_no_sorry MeyerProblem.Gaussian.exists_polynomialGaussianSpan_weighted_near
assert_no_sorry MeyerProblem.Gaussian.fourier_mem_polynomialGaussianSpan
assert_no_sorry MeyerProblem.Gaussian.fourierInv_mem_polynomialGaussianSpan
assert_no_sorry MeyerProblem.Gaussian.schwartzConvolution_mem_polynomialGaussianSpan
assert_no_sorry MeyerProblem.Gaussian.smallGaussian_mul_tendsto
assert_no_sorry MeyerProblem.Gaussian.schwartzConvolution_smallHeatKernel_tendsto
assert_no_sorry MeyerProblem.Gaussian.exists_span_convolution_near
assert_no_sorry MeyerProblem.Gaussian.dense_polynomialGaussianSpan
assert_no_sorry MeyerProblem.Gaussian.temperedDistribution_eq_zero_of_annihilates_span
assert_no_sorry MeyerProblem.Gaussian.evenGaussian_totality
assert_no_sorry MeyerProblem.Gaussian.oddGaussian_totality

end

end MeyerProblem.Checks
