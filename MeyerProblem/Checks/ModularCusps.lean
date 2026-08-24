import MeyerProblem.Modular.Cusps
import Mathlib.Util.AssertNoSorry

/-!
# Level-four cusp regression checks

Checks the three selected cusp representatives, their scaling actions and exact widths, the
Fricke exchange, and period one of a weight-zero invariant function after pullback by `sigma`.
-/

namespace MeyerProblem.Checks

noncomputable section

open Matrix Matrix.SpecialLinearGroup OnePoint
open scoped MatrixGroups
open MeyerProblem.Modular

example : infinityCusp ∈ concreteCuspRepresentatives :=
  infinityCusp_mem_concreteCuspRepresentatives

example : zeroCusp ∈ concreteCuspRepresentatives :=
  zeroCusp_mem_concreteCuspRepresentatives

example : halfCusp ∈ concreteCuspRepresentatives :=
  halfCusp_mem_concreteCuspRepresentatives

example : IsCusp infinityCusp (Gamma0Four : Subgroup (GL (Fin 2) ℝ)) :=
  infinityCusp_isCusp

example : IsCusp zeroCusp (Gamma0Four : Subgroup (GL (Fin 2) ℝ)) :=
  zeroCusp_isCusp

example : IsCusp halfCusp (Gamma0Four : Subgroup (GL (Fin 2) ℝ)) :=
  halfCusp_isCusp

example : zeroCuspScalingGL • infinityCusp = zeroCusp :=
  zeroCuspScaling_smul_infinity

example : sigmaGL • infinityCusp = halfCusp :=
  halfCuspScaling_smul_infinity

example : W4GL • infinityCusp = zeroCusp :=
  W4GL_smul_infinityCusp

example : W4GL • zeroCusp = infinityCusp :=
  W4GL_smul_zeroCusp

example : cuspTranslation zeroCuspScaling 4 = U :=
  zeroCuspTranslation_four

example : cuspTranslation halfCuspScaling 1 = halfCuspStabilizer :=
  halfCuspTranslation_one

example : IsExactCuspWidth infinityCuspScaling 1 :=
  infinityCusp_exactWidth

example : IsExactCuspWidth zeroCuspScaling 4 :=
  zeroCusp_exactWidth

example : IsExactCuspWidth halfCuspScaling 1 :=
  halfCusp_exactWidth

example {A : Type*} (f : UpperHalfPlane → A)
    (hf : ∀ (g : SL(2, ℤ)), g ∈ Gamma0Four → ∀ z, f (g • z) = f z)
    (z : UpperHalfPlane) :
    halfCuspPullback f ((1 : ℝ) +ᵥ z) = halfCuspPullback f z :=
  halfCuspPullback_vadd_one_of_invariant f hf z

example {A : Type*} (f : UpperHalfPlane → A)
    (hf : ∀ (g : SL(2, ℤ)), g ∈ Gamma0Four → ∀ z, f (g • z) = f z) :
    Function.Periodic (halfCuspPullback f ∘ UpperHalfPlane.ofComplex) 1 :=
  halfCuspPullback_periodic_comp_ofComplex_of_invariant f hf

assert_no_sorry MeyerProblem.Modular.instFiniteIndexGamma0Four
assert_no_sorry MeyerProblem.Modular.infinityCusp_isCusp
assert_no_sorry MeyerProblem.Modular.zeroCusp_isCusp
assert_no_sorry MeyerProblem.Modular.halfCusp_isCusp
assert_no_sorry MeyerProblem.Modular.zeroCuspScaling_smul_infinity
assert_no_sorry MeyerProblem.Modular.halfCuspScaling_smul_infinity
assert_no_sorry MeyerProblem.Modular.W4GL_smul_infinityCusp
assert_no_sorry MeyerProblem.Modular.W4GL_smul_zeroCusp
assert_no_sorry MeyerProblem.Modular.coe_infinityCuspTranslation
assert_no_sorry MeyerProblem.Modular.coe_zeroCuspTranslation
assert_no_sorry MeyerProblem.Modular.coe_halfCuspTranslation
assert_no_sorry MeyerProblem.Modular.zeroCuspTranslation_four
assert_no_sorry MeyerProblem.Modular.halfCuspTranslation_one
assert_no_sorry MeyerProblem.Modular.infinityCusp_exactWidth
assert_no_sorry MeyerProblem.Modular.zeroCusp_exactWidth
assert_no_sorry MeyerProblem.Modular.halfCusp_exactWidth
assert_no_sorry MeyerProblem.Modular.TGL_smul_infinityCusp
assert_no_sorry MeyerProblem.Modular.UGL_smul_zeroCusp
assert_no_sorry MeyerProblem.Modular.halfCuspStabilizer_smul_halfCusp
assert_no_sorry MeyerProblem.Modular.halfCuspPullback_vadd_one_of_invariant
assert_no_sorry MeyerProblem.Modular.halfCuspPullback_periodic_comp_ofComplex_of_invariant

end

end MeyerProblem.Checks
