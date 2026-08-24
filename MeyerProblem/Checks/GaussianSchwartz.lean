import MeyerProblem.Gaussian.Schwartz
import Mathlib.Util.AssertNoSorry

/-!
# Gaussian Schwartz-function regression checks
-/

namespace MeyerProblem.Checks

noncomputable section

open MeyerProblem.Gaussian

example (x : ℝ) : gaussian UpperHalfPlane.I (-x) = gaussian UpperHalfPlane.I x := by
  simp

example (x : ℝ) : oddGaussian UpperHalfPlane.I (-x) = -oddGaussian UpperHalfPlane.I x := by
  simp

example (z : UpperHalfPlane) : schwartzReflectionCLM (gaussian z) = gaussian z := by
  simp

example (z : UpperHalfPlane) : schwartzReflectionCLM (oddGaussian z) = -oddGaussian z := by
  simp

assert_no_sorry MeyerProblem.Gaussian.iteratedDeriv_polynomial_mul_cexp_neg_quadratic
assert_no_sorry MeyerProblem.Gaussian.exists_polynomial_mul_cexp_neg_quadratic_bound
assert_no_sorry MeyerProblem.Gaussian.polynomialGaussian
assert_no_sorry MeyerProblem.Gaussian.iteratedDeriv_polynomialGaussian
assert_no_sorry MeyerProblem.Gaussian.gaussian_even
assert_no_sorry MeyerProblem.Gaussian.iteratedDeriv_gaussian
assert_no_sorry MeyerProblem.Gaussian.oddGaussian_odd
assert_no_sorry MeyerProblem.Gaussian.iteratedDeriv_oddGaussian
assert_no_sorry MeyerProblem.Gaussian.schwartzReflectionCLM_gaussian
assert_no_sorry MeyerProblem.Gaussian.schwartzReflectionCLM_oddGaussian

end

end MeyerProblem.Checks
