import MeyerProblem.Modular.Gamma0Four
import Mathlib.Util.AssertNoSorry

/-!
# Level-four congruence subgroup regression checks
-/

namespace MeyerProblem.Checks

noncomputable section

open MeyerProblem.Modular
open Matrix
open scoped MatrixGroups

example (γ : SL(2, ℤ)) : γ ∈ Gamma0Four ↔ (4 : ℤ) ∣ γ 1 0 :=
  mem_Gamma0Four_iff γ

example : T ∈ Gamma0Four :=
  T_mem_Gamma0Four

example : U ∈ Gamma0Four :=
  U_mem_Gamma0Four

example : halfCuspStabilizer ∈ Gamma0Four :=
  halfCuspStabilizer_mem_Gamma0Four

example : Gamma0Four = Subgroup.closure {T, U, (-1 : SL(2, ℤ))} :=
  Gamma0Four_eq_closure_generators

example {α : Type*} (f : UpperHalfPlane → α)
    (hT : ∀ z, f (T • z) = f z) (hU : ∀ z, f (U • z) = f z)
    (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0Four) (z : UpperHalfPlane) :
    f (γ • z) = f z :=
  invariant_under_Gamma0Four f hT hU γ hγ z

example {α : Type*} (f : UpperHalfPlane → α)
    (hT : ∀ z, f (T • z) = f z) (hU : ∀ z, f (U • z) = f z)
    (γ : SL(2, ℤ)) (hγ : (4 : ℤ) ∣ γ 1 0) (z : UpperHalfPlane) :
    f (γ • z) = f z :=
  invariant_of_four_dvd_lowerLeft f hT hU γ hγ z

assert_no_sorry MeyerProblem.Modular.mem_Gamma0Four_iff
assert_no_sorry MeyerProblem.Modular.mem_gamma0FourWordSubgroup_of_four_dvd_lowerLeft
assert_no_sorry MeyerProblem.Modular.gamma0FourWordSubgroup_eq
assert_no_sorry MeyerProblem.Modular.Gamma0Four_eq_closure_generators
assert_no_sorry MeyerProblem.Modular.invariant_under_Gamma0Four
assert_no_sorry MeyerProblem.Modular.invariant_of_four_dvd_lowerLeft
assert_no_sorry MeyerProblem.Modular.invariant_under_Gamma0Four_iff

end

end MeyerProblem.Checks
