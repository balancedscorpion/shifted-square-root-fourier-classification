import MeyerProblem.Modular.CuspClassification
import Mathlib.Util.AssertNoSorry

/-!
# Level-four cusp-classification regression checks

Checks the three explicit parity reducers, exhaustive classification for integral representatives
and real cusps, and the resulting three-representative reduction principle.
-/

namespace MeyerProblem.Checks

noncomputable section

open Matrix Matrix.SpecialLinearGroup OnePoint
open scoped MatrixGroups
open MeyerProblem.Modular

example (g : SL(2, ℤ)) (hc : (4 : ℤ) ∣ g 1 0) :
    infinityCuspReducer g ∈ Gamma0Four :=
  infinityCuspReducer_mem_Gamma0Four g hc

example (g : SL(2, ℤ)) (hc : ¬ (2 : ℤ) ∣ g 1 0) :
    zeroCuspReducer g ∈ Gamma0Four :=
  zeroCuspReducer_mem_Gamma0Four g hc

example (g : SL(2, ℤ)) (h2 : (2 : ℤ) ∣ g 1 0) (h4 : ¬ (4 : ℤ) ∣ g 1 0) :
    halfCuspReducer g ∈ Gamma0Four :=
  halfCuspReducer_mem_Gamma0Four g h2 h4

example (g : SL(2, ℤ)) :
    toRealGL (infinityCuspReducer g) •
        (toRealGL g • (∞ : OnePoint ℝ)) = infinityCusp :=
  infinityCuspReducer_smul g

example (g : SL(2, ℤ)) :
    toRealGL (zeroCuspReducer g) •
        (toRealGL g • (∞ : OnePoint ℝ)) = zeroCusp :=
  zeroCuspReducer_smul g

example (g : SL(2, ℤ)) :
    toRealGL (halfCuspReducer g) •
        (toRealGL g • (∞ : OnePoint ℝ)) = halfCusp :=
  halfCuspReducer_smul g

example (g : SL(2, ℤ)) :
    ∃ γ : SL(2, ℤ), γ ∈ Gamma0Four ∧
      (toRealGL γ • (toRealGL g • (∞ : OnePoint ℝ)) = infinityCusp ∨
        toRealGL γ • (toRealGL g • (∞ : OnePoint ℝ)) = zeroCusp ∨
          toRealGL γ • (toRealGL g • (∞ : OnePoint ℝ)) = halfCusp) :=
  slCusp_classification g

example {c : OnePoint ℝ}
    (hc : IsCusp c (Gamma0Four : Subgroup (GL (Fin 2) ℝ))) :
    ∃ γ : SL(2, ℤ), γ ∈ Gamma0Four ∧
      (toRealGL γ • c = infinityCusp ∨
        toRealGL γ • c = zeroCusp ∨ toRealGL γ • c = halfCusp) :=
  cusp_classification hc

example {c : OnePoint ℝ}
    (hc : IsCusp c (Gamma0Four : Subgroup (GL (Fin 2) ℝ))) :
    ∃ γ : SL(2, ℤ), γ ∈ Gamma0Four ∧
      toRealGL γ • c ∈ concreteCuspRepresentatives :=
  cusp_classification_mem_representatives hc

example (P : OnePoint ℝ → Prop)
    (hP : ∀ (γ : SL(2, ℤ)), γ ∈ Gamma0Four → ∀ c,
      P (toRealGL γ • c) ↔ P c)
    (hInf : P infinityCusp) (h0 : P zeroCusp) (hhalf : P halfCusp)
    {c : OnePoint ℝ} (hc : IsCusp c (Gamma0Four : Subgroup (GL (Fin 2) ℝ))) : P c :=
  cusp_property_of_three_representatives P hP hInf h0 hhalf hc

assert_no_sorry MeyerProblem.Modular.infinityCuspReducer_lowerLeft
assert_no_sorry MeyerProblem.Modular.zeroCuspReducer_lowerLeft
assert_no_sorry MeyerProblem.Modular.halfCuspReducer_lowerLeft
assert_no_sorry MeyerProblem.Modular.infinityCuspReducer_mem_Gamma0Four
assert_no_sorry MeyerProblem.Modular.zeroCuspReducer_mem_Gamma0Four
assert_no_sorry MeyerProblem.Modular.halfCuspReducer_mem_Gamma0Four
assert_no_sorry MeyerProblem.Modular.infinityCuspReducer_smul
assert_no_sorry MeyerProblem.Modular.zeroCuspReducer_smul
assert_no_sorry MeyerProblem.Modular.halfCuspReducer_smul
assert_no_sorry MeyerProblem.Modular.slCusp_classification
assert_no_sorry MeyerProblem.Modular.cusp_classification
assert_no_sorry MeyerProblem.Modular.cusp_classification_mem_representatives
assert_no_sorry MeyerProblem.Modular.cusp_property_of_three_representatives

end

end MeyerProblem.Checks
