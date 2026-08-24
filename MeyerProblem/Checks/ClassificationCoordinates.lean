import MeyerProblem.Classification.Coordinates
import Mathlib.Util.AssertNoSorry

/-!
# Generator-coordinate regression checks
-/

namespace MeyerProblem.Checks

noncomputable section

open MeyerProblem.Classification

example {theta : ℝ} (htheta : 0 < theta) (htheta8 : theta ≤ 1 / 8) :
    (ℂ × ℂ) ≃ₗ[ℂ] MeyerSpace theta htheta.le :=
  evenOddCoordinateEquiv htheta htheta8

example {theta : ℝ} (htheta : 0 < theta) (htheta8 : theta ≤ 1 / 8)
    (p : ℂ × ℂ) :
    evenOddCoordinateEquiv htheta htheta8 p =
      p.1 • (evenGenerator theta htheta htheta8).1 +
        p.2 • (oddGenerator theta htheta (by linarith)).1 := by
  simp

example {theta : ℝ} (htheta : 0 < theta) (htheta8 : 1 / 8 < theta)
    (htheta38 : theta ≤ 3 / 8) :
    ℂ ≃ₗ[ℂ] MeyerSpace theta htheta.le :=
  oddCoordinateEquiv htheta htheta8 htheta38

example {theta : ℝ} (htheta : 0 < theta) (htheta8 : 1 / 8 < theta)
    (htheta38 : theta ≤ 3 / 8) (d : ℂ) :
    oddCoordinateEquiv htheta htheta8 htheta38 d =
      d • (oddGenerator theta htheta htheta38).1 := by
  simp

assert_no_sorry MeyerProblem.Classification.evenOddCoordinateLinearMap
assert_no_sorry MeyerProblem.Classification.evenOddCoordinateLinearMap_apply
assert_no_sorry MeyerProblem.Classification.evenOddCoordinateEquiv
assert_no_sorry MeyerProblem.Classification.evenOddCoordinateEquiv_apply
assert_no_sorry MeyerProblem.Classification.oddCoordinateLinearMap
assert_no_sorry MeyerProblem.Classification.oddCoordinateLinearMap_apply
assert_no_sorry MeyerProblem.Classification.oddCoordinateEquiv
assert_no_sorry MeyerProblem.Classification.oddCoordinateEquiv_apply

end


end MeyerProblem.Checks
