import MeyerProblem.Gaussian.ParameterHolomorphy
import Mathlib.Util.AssertNoSorry

/-!
# Gaussian parameter-holomorphy regression checks
-/

namespace MeyerProblem.Checks

noncomputable section

open Filter MeyerProblem.Gaussian Set
open scoped Manifold Topology

example {K : Set UpperHalfPlane} (hK : IsCompact K) (k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K,
      SchwartzMap.seminorm ℂ k n (gaussian z) ≤ C :=
  exists_compact_gaussian_seminorm_bound hK k n

example {K : Set UpperHalfPlane} (hK : IsCompact K) (k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K,
      SchwartzMap.seminorm ℂ k n (oddGaussian z) ≤ C :=
  exists_compact_oddGaussian_seminorm_bound hK k n

example (P : Polynomial ℂ) (z : UpperHalfPlane) :
    Tendsto
      (fun h : ℂ ↦ h⁻¹ •
        (polynomialGaussianExtension P ((z : ℂ) + h) -
          polynomialGaussianExtension P z))
      (nhdsWithin 0 {0}ᶜ) (nhds (polynomialGaussianParameterDerivative P z)) :=
  tendsto_polynomialGaussian_slope P z

example (T : TemperedDistribution ℝ ℂ) (z : UpperHalfPlane) :
    HasDerivAt (fun w : ℂ ↦ T (gaussianExtension w))
      (T (polynomialGaussian
        (Polynomial.C (2 * (Real.pi : ℂ) * Complex.I) * Polynomial.X ^ 2)
        (upperHalfPlaneCoefficient z) (upperHalfPlaneCoefficient_re_pos z))) (z : ℂ) := by
  simpa only [gaussianParameterDerivative_eq] using
    hasDerivAt_temperedDistribution_gaussian T z

example (T : TemperedDistribution ℝ ℂ) (z : UpperHalfPlane) :
    HasDerivAt (fun w : ℂ ↦ T (oddGaussianExtension w))
      (T (polynomialGaussian
        (Polynomial.C (2 * (Real.pi : ℂ) * Complex.I) * Polynomial.X ^ 3)
        (upperHalfPlaneCoefficient z) (upperHalfPlaneCoefficient_re_pos z))) (z : ℂ) := by
  simpa only [oddGaussianParameterDerivative_eq] using
    hasDerivAt_temperedDistribution_oddGaussian T z

example (T : TemperedDistribution ℝ ℂ) :
    MDiff (fun z : UpperHalfPlane ↦ T (gaussian z)) :=
  mdifferentiable_temperedDistribution_gaussian T

example (T : TemperedDistribution ℝ ℂ) :
    MDiff (fun z : UpperHalfPlane ↦ T (oddGaussian z)) :=
  mdifferentiable_temperedDistribution_oddGaussian T

assert_no_sorry MeyerProblem.Gaussian.exists_compact_polynomialGaussian_seminorm_bound
assert_no_sorry MeyerProblem.Gaussian.exists_compact_gaussian_seminorm_bound
assert_no_sorry MeyerProblem.Gaussian.exists_compact_oddGaussian_seminorm_bound
assert_no_sorry MeyerProblem.Gaussian.tendsto_polynomialGaussian_slope
assert_no_sorry MeyerProblem.Gaussian.hasDerivAt_temperedDistribution_polynomialGaussian
assert_no_sorry MeyerProblem.Gaussian.hasDerivAt_temperedDistribution_polynomialGaussian_explicit
assert_no_sorry MeyerProblem.Gaussian.mdifferentiable_temperedDistribution_polynomialGaussian
assert_no_sorry MeyerProblem.Gaussian.gaussianParameterDerivative_eq
assert_no_sorry MeyerProblem.Gaussian.oddGaussianParameterDerivative_eq
assert_no_sorry MeyerProblem.Gaussian.hasDerivAt_temperedDistribution_gaussian
assert_no_sorry MeyerProblem.Gaussian.hasDerivAt_temperedDistribution_oddGaussian
assert_no_sorry MeyerProblem.Gaussian.mdifferentiable_temperedDistribution_gaussian
assert_no_sorry MeyerProblem.Gaussian.mdifferentiable_temperedDistribution_oddGaussian

end

end MeyerProblem.Checks
