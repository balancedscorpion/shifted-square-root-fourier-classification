import MeyerProblem.Gaussian.Fourier
import Mathlib.Util.AssertNoSorry

/-!
# Gaussian Fourier-transform regression checks
-/

namespace MeyerProblem.Checks

noncomputable section

open MeyerProblem.Gaussian
open scoped FourierTransform

example (z : UpperHalfPlane) : fourierParameter (fourierParameter z) = z := by
  simp

example (z : UpperHalfPlane) :
    𝓕 (gaussian z) =
      rightHalfPower (upperToRightHalfPlane z) (-(1 / 2 : ℝ)) •
        gaussian (fourierParameter z) :=
  fourier_gaussian z

example (z : UpperHalfPlane) :
    𝓕 (oddGaussian z) =
      (-Complex.I * rightHalfPower (upperToRightHalfPlane z) (-(3 / 2 : ℝ))) •
        oddGaussian (fourierParameter z) :=
  fourier_oddGaussian z

example (z : UpperHalfPlane) : 𝓕 (𝓕 (gaussian z)) = gaussian z := by
  simp

example (z : UpperHalfPlane) : 𝓕 (𝓕 (oddGaussian z)) = -oddGaussian z := by
  simp

example (T : TemperedDistribution ℝ ℂ) (z : UpperHalfPlane) :
    T (𝓕 (gaussian z)) =
      rightHalfPower (upperToRightHalfPlane z) (-(1 / 2 : ℝ)) *
        T (gaussian (fourierParameter z)) :=
  tempered_apply_fourier_gaussian T z

assert_no_sorry MeyerProblem.Gaussian.fourierParameter
assert_no_sorry MeyerProblem.Gaussian.rightHalfPower_neg_half_eq
assert_no_sorry MeyerProblem.Gaussian.fourier_gaussian_apply
assert_no_sorry MeyerProblem.Gaussian.deriv_gaussian_apply
assert_no_sorry MeyerProblem.Gaussian.fourier_oddGaussian_apply_div
assert_no_sorry MeyerProblem.Gaussian.oddFourierFactor_eq
assert_no_sorry MeyerProblem.Gaussian.fourier_oddGaussian_apply
assert_no_sorry MeyerProblem.Gaussian.fourier_gaussian
assert_no_sorry MeyerProblem.Gaussian.fourier_oddGaussian
assert_no_sorry MeyerProblem.Gaussian.tempered_apply_fourier_gaussian
assert_no_sorry MeyerProblem.Gaussian.tempered_apply_fourier_oddGaussian
assert_no_sorry MeyerProblem.Gaussian.fourierParameter_involutive
assert_no_sorry MeyerProblem.Gaussian.fourier_sq_gaussian
assert_no_sorry MeyerProblem.Gaussian.fourier_sq_oddGaussian

end

end MeyerProblem.Checks
