import Mathlib.NumberTheory.ModularForms.Cusps
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import MeyerProblem.Modular.Gamma0Four

/-!
# The three concrete cusps of level four

This file packages the concrete cusp data used by the level-four argument.  It records the points
`∞`, `0`, and `1 / 2`, their chosen scaling matrices, their exact positive integral widths, and
the corresponding stabilizers.  The final theorem turns weight-zero `Γ₀(4)`-invariance into
genuine period one after pullback by `sigma`.

No exhaustive classification of all `Γ₀(4)`-orbits on `ℙ¹(ℚ)` is asserted here.
-/

namespace MeyerProblem

noncomputable section

open Matrix Matrix.SpecialLinearGroup OnePoint
open scoped MatrixGroups

namespace Modular

/-- The standard finite-index instance specialized to the named level-four subgroup. -/
instance instFiniteIndexGamma0Four : Gamma0Four.FiniteIndex := by
  change (CongruenceSubgroup.Gamma0 4).FiniteIndex
  infer_instance

/-- The cusp at infinity. -/
def infinityCusp : OnePoint ℝ :=
  ∞

/-- The cusp at zero. -/
def zeroCusp : OnePoint ℝ :=
  (0 : ℝ)

/-- The cusp at one half. -/
def halfCusp : OnePoint ℝ :=
  (1 / 2 : ℝ)

/-- The selected concrete cusp representatives.  This set is not claimed here to classify all
orbits abstractly. -/
def concreteCuspRepresentatives : Set (OnePoint ℝ) :=
  {infinityCusp, zeroCusp, halfCusp}

@[simp]
theorem infinityCusp_mem_concreteCuspRepresentatives :
    infinityCusp ∈ concreteCuspRepresentatives := by
  simp [concreteCuspRepresentatives]

@[simp]
theorem zeroCusp_mem_concreteCuspRepresentatives :
    zeroCusp ∈ concreteCuspRepresentatives := by
  simp [concreteCuspRepresentatives]

@[simp]
theorem halfCusp_mem_concreteCuspRepresentatives :
    halfCusp ∈ concreteCuspRepresentatives := by
  simp [concreteCuspRepresentatives]

/-- The identity is the scaling matrix at infinity. -/
def infinityCuspScaling : SL(2, ℤ) :=
  1

/-- The usual inversion matrix is the scaling matrix at zero. -/
def zeroCuspScaling : SL(2, ℤ) :=
  ModularGroup.S

/-- The matrix `[[1, 0], [2, 1]]` is the scaling matrix at one half. -/
def halfCuspScaling : SL(2, ℤ) :=
  sigma

/-- The real general-linear lift of the scaling matrix at zero. -/
def zeroCuspScalingGL : GL (Fin 2) ℝ :=
  toRealGL zeroCuspScaling

@[simp]
theorem coe_zeroCuspScalingGL :
    (zeroCuspScalingGL : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0] := by
  change ((ModularGroup.S : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = _
  rw [SpecialLinearGroup.coe_matrix_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.map_apply, ModularGroup.S]

@[simp]
theorem infinityCuspScaling_smul_infinity :
    toRealGL infinityCuspScaling • infinityCusp = infinityCusp := by
  change toRealGL (1 : SL(2, ℤ)) • (∞ : OnePoint ℝ) = ∞
  rw [OnePoint.smul_infty_eq_ite]
  simp [toRealGL]

@[simp]
theorem zeroCuspScaling_smul_infinity :
    zeroCuspScalingGL • infinityCusp = zeroCusp := by
  change zeroCuspScalingGL • (∞ : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ)
  rw [OnePoint.smul_infty_eq_ite]
  simp

@[simp]
theorem halfCuspScaling_smul_infinity :
    sigmaGL • infinityCusp = halfCusp := by
  change sigmaGL • (∞ : OnePoint ℝ) = ((1 / 2 : ℝ) : OnePoint ℝ)
  rw [OnePoint.smul_infty_eq_ite]
  norm_num

/-- All three selected points are genuine cusps for the real image of `Γ₀(4)`. -/
theorem infinityCusp_isCusp :
    IsCusp infinityCusp (Gamma0Four : Subgroup (GL (Fin 2) ℝ)) := by
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff]
  exact ⟨(∞ : OnePoint ℚ), by simp [infinityCusp]⟩

theorem zeroCusp_isCusp :
    IsCusp zeroCusp (Gamma0Four : Subgroup (GL (Fin 2) ℝ)) := by
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff]
  exact ⟨((0 : ℚ) : OnePoint ℚ), by norm_num [zeroCusp]⟩

theorem halfCusp_isCusp :
    IsCusp halfCusp (Gamma0Four : Subgroup (GL (Fin 2) ℝ)) := by
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff]
  exact ⟨((1 / 2 : ℚ) : OnePoint ℚ), by norm_num [halfCusp]⟩

/-- The Fricke involution exchanges infinity and zero on the projective real line. -/
@[simp]
theorem W4GL_smul_infinityCusp :
    W4GL • infinityCusp = zeroCusp := by
  change W4GL • (∞ : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ)
  rw [OnePoint.smul_infty_eq_ite]
  simp

@[simp]
theorem W4GL_smul_zeroCusp :
    W4GL • zeroCusp = infinityCusp := by
  change W4GL • ((0 : ℝ) : OnePoint ℝ) = ∞
  rw [OnePoint.smul_some_eq_ite]
  simp

/-- Conjugating an integral translation by a scaling matrix. -/
def cuspTranslation (g : SL(2, ℤ)) (n : ℤ) : SL(2, ℤ) :=
  g * T ^ n * g⁻¹

@[simp]
theorem coe_infinityCuspTranslation (n : ℤ) :
    (cuspTranslation infinityCuspScaling n : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, n; 0, 1] := by
  simp [cuspTranslation, infinityCuspScaling, coe_T_zpow]

@[simp]
theorem coe_zeroCuspTranslation (n : ℤ) :
    (cuspTranslation zeroCuspScaling n : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, 0; -n, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cuspTranslation, zeroCuspScaling, ModularGroup.S_inv, coe_T_zpow]

@[simp]
theorem coe_halfCuspTranslation (n : ℤ) :
    (cuspTranslation halfCuspScaling n : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1 - 2 * n, n; -4 * n, 2 * n + 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cuspTranslation, halfCuspScaling, coe_T_zpow, Matrix.mul_apply,
      Fin.sum_univ_two] <;>
    ring

@[simp]
theorem infinityCuspTranslation_one :
    cuspTranslation infinityCuspScaling 1 = T := by
  simp [cuspTranslation, infinityCuspScaling]

/-- The width-four translation at zero is exactly `S T⁴ S⁻¹ = U`. -/
@[simp]
theorem zeroCuspTranslation_four :
    cuspTranslation zeroCuspScaling 4 = U := by
  change ModularGroup.S * T ^ (4 : ℤ) * ModularGroup.S⁻¹ = U
  rw [zpow_ofNat]
  exact U_eq_S_T_four_S_inv.symm

/-- The width-one translation at one half is the chosen conjugate `sigma T sigma⁻¹`. -/
@[simp]
theorem halfCuspTranslation_one :
    cuspTranslation halfCuspScaling 1 = halfCuspStabilizer := by
  simp [cuspTranslation, halfCuspScaling, halfCuspStabilizer]

theorem infinityCuspTranslation_mem_Gamma0Four (n : ℤ) :
    cuspTranslation infinityCuspScaling n ∈ Gamma0Four := by
  rw [mem_Gamma0Four_iff]
  simp

theorem zeroCuspTranslation_mem_Gamma0Four_iff (n : ℤ) :
    cuspTranslation zeroCuspScaling n ∈ Gamma0Four ↔ (4 : ℤ) ∣ n := by
  rw [mem_Gamma0Four_iff]
  simp

theorem halfCuspTranslation_mem_Gamma0Four (n : ℤ) :
    cuspTranslation halfCuspScaling n ∈ Gamma0Four := by
  rw [mem_Gamma0Four_iff]
  refine ⟨-n, ?_⟩
  simp

/-- A positive natural number is the exact integral width of a chosen scaling matrix if its
translation lies in `Γ₀(4)` and no smaller positive translation does. -/
def IsExactCuspWidth (g : SL(2, ℤ)) (w : ℕ) : Prop :=
  0 < w ∧
    cuspTranslation g (w : ℤ) ∈ Gamma0Four ∧
      ∀ n : ℕ, 0 < n → cuspTranslation g (n : ℤ) ∈ Gamma0Four → w ≤ n

theorem infinityCusp_exactWidth :
    IsExactCuspWidth infinityCuspScaling 1 := by
  refine ⟨by norm_num, infinityCuspTranslation_mem_Gamma0Four 1, ?_⟩
  intro n hn _
  omega

theorem zeroCusp_exactWidth :
    IsExactCuspWidth zeroCuspScaling 4 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · change cuspTranslation zeroCuspScaling (4 : ℤ) ∈ Gamma0Four
    rw [zeroCuspTranslation_four]
    exact U_mem_Gamma0Four
  · intro n hn hmem
    have hdivZ : (4 : ℤ) ∣ (n : ℤ) :=
      (zeroCuspTranslation_mem_Gamma0Four_iff (n : ℤ)).mp hmem
    have hdivN : (4 : ℕ) ∣ n := by
      exact_mod_cast hdivZ
    exact Nat.le_of_dvd hn hdivN

theorem halfCusp_exactWidth :
    IsExactCuspWidth halfCuspScaling 1 := by
  refine ⟨by norm_num, halfCuspTranslation_mem_Gamma0Four 1, ?_⟩
  intro n hn _
  omega

/-- The three width generators fix their corresponding cusps. -/
@[simp]
theorem TGL_smul_infinityCusp :
    TGL • infinityCusp = infinityCusp := by
  change TGL • (∞ : OnePoint ℝ) = ∞
  rw [OnePoint.smul_infty_eq_ite]
  simp

@[simp]
theorem UGL_smul_zeroCusp :
    UGL • zeroCusp = zeroCusp := by
  change UGL • ((0 : ℝ) : OnePoint ℝ) = (0 : ℝ)
  rw [OnePoint.smul_some_eq_ite]
  norm_num

@[simp]
theorem halfCuspStabilizer_smul_halfCusp :
    toRealGL halfCuspStabilizer • halfCusp = halfCusp := by
  change toRealGL halfCuspStabilizer • ((1 / 2 : ℝ) : OnePoint ℝ) = (1 / 2 : ℝ)
  rw [OnePoint.smul_some_eq_ite]
  norm_num [toRealGL, coe_halfCuspStabilizer]

/-- Pullback of a function by the scaling matrix at the cusp `1 / 2`. -/
def halfCuspPullback {A : Type*} (f : UpperHalfPlane → A) (z : UpperHalfPlane) : A :=
  f (sigma • z)

/-- Weight-zero `Γ₀(4)`-invariance gives genuine translation invariance by one after
pullback to the cusp `1 / 2`. -/
theorem halfCuspPullback_vadd_one_of_invariant {A : Type*}
    (f : UpperHalfPlane → A)
    (hf : ∀ (g : SL(2, ℤ)), g ∈ Gamma0Four → ∀ z, f (g • z) = f z)
    (z : UpperHalfPlane) :
    halfCuspPullback f ((1 : ℝ) +ᵥ z) = halfCuspPullback f z := by
  have h := hf halfCuspStabilizer halfCuspStabilizer_mem_Gamma0Four (sigma • z)
  simpa only [halfCuspPullback, halfCuspStabilizer, mul_smul, inv_smul_smul,
    T_smul] using h

/-- Period-one form expected by mathlib's cusp-function API. -/
theorem halfCuspPullback_periodic_comp_ofComplex_of_invariant {A : Type*}
    (f : UpperHalfPlane → A)
    (hf : ∀ (g : SL(2, ℤ)), g ∈ Gamma0Four → ∀ z, f (g • z) = f z) :
    Function.Periodic (halfCuspPullback f ∘ UpperHalfPlane.ofComplex) 1 := by
  intro z
  by_cases hz : 0 < z.im
  · have hz' : 0 < (z + 1).im := by simpa using hz
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz,
      UpperHalfPlane.ofComplex_apply_of_im_pos hz']
    have harg :
        (⟨z + 1, hz'⟩ : UpperHalfPlane) =
          (1 : ℝ) +ᵥ (⟨z, hz⟩ : UpperHalfPlane) := by
      apply UpperHalfPlane.ext
      simp only [UpperHalfPlane.coe_vadd]
      push_cast
      ring
    rw [harg]
    exact halfCuspPullback_vadd_one_of_invariant f hf ⟨z, hz⟩
  · have hzle : z.im ≤ 0 := le_of_not_gt hz
    have hzle' : (z + 1).im ≤ 0 := by simpa using hzle
    rw [Function.comp_apply, Function.comp_apply,
      UpperHalfPlane.ofComplex_apply_eq_of_im_nonpos hzle' hzle]

end Modular

end

end MeyerProblem
