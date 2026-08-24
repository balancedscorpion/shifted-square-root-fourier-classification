import MeyerProblem.Modular.Matrices
import Mathlib.Util.AssertNoSorry

/-!
# Level-four matrix regression checks
-/

namespace MeyerProblem.Checks

noncomputable section

open MeyerProblem.Modular
open Matrix
open scoped MatrixGroups

example : sigma ^ 2 = U⁻¹ := sigma_sq

example :
    (halfCuspStabilizer : Matrix (Fin 2) (Fin 2) ℤ) = !![-1, 1; -4, 3] :=
  coe_halfCuspStabilizer

example (z : UpperHalfPlane) : W4 (W4 z) = z :=
  W4_involutive z

example (z : UpperHalfPlane) : U • z = W4 (T • W4 z) :=
  U_smul_eq_W4_T_W4 z

example :
    ProjGenLinGroup.mk (W4GL * TGL * W4GL) = ProjGenLinGroup.mk UGL :=
  W4_T_W4_projective

assert_no_sorry MeyerProblem.Modular.T
assert_no_sorry MeyerProblem.Modular.U
assert_no_sorry MeyerProblem.Modular.sigma
assert_no_sorry MeyerProblem.Modular.coe_U_zpow
assert_no_sorry MeyerProblem.Modular.sigma_sq
assert_no_sorry MeyerProblem.Modular.halfCuspStabilizer
assert_no_sorry MeyerProblem.Modular.W4GL
assert_no_sorry MeyerProblem.Modular.W4GL_sq
assert_no_sorry MeyerProblem.Modular.W4GL_TGL_W4GL
assert_no_sorry MeyerProblem.Modular.W4_T_W4_projective
assert_no_sorry MeyerProblem.Modular.W4GL_not_integral
assert_no_sorry MeyerProblem.Modular.W4
assert_no_sorry MeyerProblem.Modular.W4_involutive
assert_no_sorry MeyerProblem.Modular.U_smul_eq_W4_T_W4

end

end MeyerProblem.Checks
