import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Algebra.Ring.Int.Units
import MeyerProblem.Basic

/-!
# Concrete level-four modular transformations

This file fixes the matrix conventions used by the level-four argument.  The integral matrices
`T`, `U`, and `sigma` live in `SL(2, ℤ)`.  The Fricke transformation `W4` is instead represented by
the positive-determinant real matrix `[[0, -1], [4, 0]]`.  Despite its integral entries, determinant
`4` means that it is not an element of `GL(2, ℤ)`.  Its square is a nonzero scalar, so it is an
involution only projectively and on the upper-half-plane action.
-/

namespace MeyerProblem

noncomputable section

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace Modular

/-- Translation by one, bundled in `SL(2, ℤ)`. -/
def T : SL(2, ℤ) :=
  ModularGroup.T

/-- The second level-four generator `[[1, 0], [-4, 1]]`. -/
def U : SL(2, ℤ) :=
  ⟨!![1, 0; -4, 1], by simp [Matrix.det_fin_two_of]⟩

/-- The cusp representative `[[1, 0], [2, 1]]`. -/
def sigma : SL(2, ℤ) :=
  ⟨!![1, 0; 2, 1], by simp [Matrix.det_fin_two_of]⟩

@[simp]
theorem coe_T : (T : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] :=
  rfl

@[simp]
theorem coe_U : (U : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -4, 1] :=
  rfl

@[simp]
theorem coe_sigma : (sigma : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 2, 1] :=
  rfl

@[simp]
theorem det_coe_T : Matrix.det (T : Matrix (Fin 2) (Fin 2) ℤ) = 1 :=
  T.prop

@[simp]
theorem det_coe_U : Matrix.det (U : Matrix (Fin 2) (Fin 2) ℤ) = 1 :=
  U.prop

@[simp]
theorem det_coe_sigma : Matrix.det (sigma : Matrix (Fin 2) (Fin 2) ℤ) = 1 :=
  sigma.prop

@[simp]
theorem coe_T_inv : ((T⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -1; 0, 1] := by
  simpa only [T] using ModularGroup.coe_T_inv

@[simp]
theorem coe_U_inv : ((U⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 4, 1] := by
  decide

@[simp]
theorem coe_sigma_inv : ((sigma⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -2, 1] := by
  decide

/-- Integral powers of the translation matrix. -/
theorem coe_T_zpow (n : ℤ) :
    ((T ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, n; 0, 1] := by
  simpa only [T] using ModularGroup.coe_T_zpow n

/-- Integral powers of the lower-unipotent level-four generator. -/
theorem coe_U_zpow (n : ℤ) :
    ((U ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -4 * n, 1] := by
  induction n with
  | zero => rw [zpow_zero, coe_one, Matrix.one_fin_two]; norm_num
  | succ n h =>
      simp_rw [_root_.zpow_add, zpow_one, coe_mul, h, coe_U, Matrix.mul_fin_two]
      ring_nf
  | pred n h =>
      simp_rw [_root_.zpow_sub, zpow_one, coe_mul, h, coe_U_inv, Matrix.mul_fin_two]
      ring_nf

/-- Integral powers of the cusp representative. -/
theorem coe_sigma_zpow (n : ℤ) :
    ((sigma ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 2 * n, 1] := by
  induction n with
  | zero => rw [zpow_zero, coe_one, Matrix.one_fin_two]; norm_num
  | succ n h =>
      simp_rw [_root_.zpow_add, zpow_one, coe_mul, h, coe_sigma, Matrix.mul_fin_two]
      ring_nf
  | pred n h =>
      simp_rw [_root_.zpow_sub, zpow_one, coe_mul, h, coe_sigma_inv, Matrix.mul_fin_two]
      ring_nf

/-- Squaring the cusp representative gives the inverse of `U`. -/
theorem sigma_sq : sigma ^ 2 = U⁻¹ := by
  apply SpecialLinearGroup.ext
  simp [pow_two]

/-- Equivalently, `U` is the square of the inverse cusp representative. -/
theorem sigma_inv_sq : sigma⁻¹ ^ 2 = U := by
  rw [inv_pow, sigma_sq, inv_inv]

/-- The usual modular inversion conjugates `T⁴` to `U`. -/
theorem U_eq_S_T_four_S_inv :
    U = ModularGroup.S * T ^ 4 * ModularGroup.S⁻¹ := by
  decide

@[simp]
theorem T_lowerLeft : T 1 0 = 0 :=
  rfl

@[simp]
theorem U_lowerLeft : U 1 0 = -4 :=
  rfl

@[simp]
theorem sigma_lowerLeft : sigma 1 0 = 2 :=
  rfl

theorem four_dvd_T_lowerLeft : (4 : ℤ) ∣ T 1 0 := by
  simp

theorem four_dvd_U_lowerLeft : (4 : ℤ) ∣ U 1 0 := by
  simp

@[simp]
theorem T_zpow_lowerLeft (n : ℤ) : (T ^ n) 1 0 = 0 := by
  rw [show (T ^ n) 1 0 = (!![1, n; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 by
    rw [← coe_T_zpow]]
  rfl

@[simp]
theorem U_zpow_lowerLeft (n : ℤ) : (U ^ n) 1 0 = -4 * n := by
  rw [show (U ^ n) 1 0 = (!![1, 0; -4 * n, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 by
    rw [← coe_U_zpow]]
  rfl

theorem four_dvd_U_zpow_lowerLeft (n : ℤ) : (4 : ℤ) ∣ (U ^ n) 1 0 := by
  rw [U_zpow_lowerLeft]
  exact ⟨-n, by ring⟩

/-- The conjugate of `T` fixing the cusp `1/2`. -/
def halfCuspStabilizer : SL(2, ℤ) :=
  sigma * T * sigma⁻¹

@[simp]
theorem coe_halfCuspStabilizer :
    (halfCuspStabilizer : Matrix (Fin 2) (Fin 2) ℤ) = !![-1, 1; -4, 3] := by
  simp [halfCuspStabilizer]

@[simp]
theorem halfCuspStabilizer_lowerLeft : halfCuspStabilizer 1 0 = -4 := by
  rw [show halfCuspStabilizer 1 0 =
      (!![-1, 1; -4, 3] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 by
    rw [← coe_halfCuspStabilizer]]
  rfl

theorem four_dvd_halfCuspStabilizer_lowerLeft :
    (4 : ℤ) ∣ halfCuspStabilizer 1 0 := by
  simp

/-- The complex fractional-linear formula for `T`. -/
def TComplex (z : ℂ) : ℂ :=
  z + 1

/-- The complex fractional-linear formula for `U`. -/
def UComplex (z : ℂ) : ℂ :=
  z / (1 - 4 * z)

/-- The complex fractional-linear formula for `sigma`. -/
def sigmaComplex (z : ℂ) : ℂ :=
  z / (2 * z + 1)

/-- The complex fractional-linear formula for `T⁻¹`. -/
def TInvComplex (z : ℂ) : ℂ :=
  z - 1

/-- The complex fractional-linear formula for `U⁻¹`. -/
def UInvComplex (z : ℂ) : ℂ :=
  z / (4 * z + 1)

/-- The complex fractional-linear formula for `sigma⁻¹`. -/
def sigmaInvComplex (z : ℂ) : ℂ :=
  z / (1 - 2 * z)

/-- The level-four Fricke formula on complex numbers. -/
def W4Complex (z : ℂ) : ℂ :=
  -1 / (4 * z)

@[simp]
theorem coe_T_smul (z : UpperHalfPlane) :
    ((T • z : UpperHalfPlane) : ℂ) = TComplex z := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [T, TComplex]

@[simp]
theorem T_smul (z : UpperHalfPlane) : T • z = (1 : ℝ) +ᵥ z := by
  simpa only [T] using UpperHalfPlane.modular_T_smul z

@[simp]
theorem coe_U_smul (z : UpperHalfPlane) :
    ((U • z : UpperHalfPlane) : ℂ) = UComplex z := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [U, UComplex]
  congr 1
  ring

@[simp]
theorem coe_sigma_smul (z : UpperHalfPlane) :
    ((sigma • z : UpperHalfPlane) : ℂ) = sigmaComplex z := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [sigma, sigmaComplex]

@[simp]
theorem coe_T_inv_smul (z : UpperHalfPlane) :
    (((T⁻¹ : SL(2, ℤ)) • z : UpperHalfPlane) : ℂ) = TInvComplex z := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [TInvComplex]
  ring

@[simp]
theorem coe_U_inv_smul (z : UpperHalfPlane) :
    (((U⁻¹ : SL(2, ℤ)) • z : UpperHalfPlane) : ℂ) = UInvComplex z := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [UInvComplex]

@[simp]
theorem coe_sigma_inv_smul (z : UpperHalfPlane) :
    (((sigma⁻¹ : SL(2, ℤ)) • z : UpperHalfPlane) : ℂ) = sigmaInvComplex z := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [sigmaInvComplex]
  congr 1
  ring

/-- The positive-determinant real matrix defining the Fricke transformation. -/
def W4GL : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![0, -1; 4, 0] (by
    norm_num [Matrix.det_fin_two])

@[simp]
theorem coe_W4GL : (W4GL : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 4, 0] :=
  rfl

@[simp]
theorem W4GL_det : W4GL.det.val = 4 := by
  norm_num [W4GL, Matrix.det_fin_two]

/-- The inverse Fricke matrix. -/
@[simp]
theorem coe_W4GL_inv :
    ((W4GL⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![0, (1 / 4 : ℝ); -1, 0] := by
  rw [GeneralLinearGroup.coe_inv, Matrix.inv_def, coe_W4GL,
    Matrix.adjugate_fin_two_of]
  norm_num [Matrix.det_fin_two, Matrix.smul_of]

/-- The real general-linear lift of an integral special-linear matrix. -/
def toRealGL (g : SL(2, ℤ)) : GL (Fin 2) ℝ :=
  ((g : SL(2, ℝ)) : GL (Fin 2) ℝ)

@[simp]
theorem toRealGL_smul (g : SL(2, ℤ)) (z : UpperHalfPlane) :
    toRealGL g • z = g • z :=
  rfl

/-- The real lift of `T`. -/
def TGL : GL (Fin 2) ℝ :=
  toRealGL T

/-- The real lift of `U`. -/
def UGL : GL (Fin 2) ℝ :=
  toRealGL U

/-- The real lift of `sigma`. -/
def sigmaGL : GL (Fin 2) ℝ :=
  toRealGL sigma

@[simp]
theorem coe_TGL : (TGL : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 1; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [TGL, toRealGL, T]

@[simp]
theorem coe_UGL : (UGL : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; -4, 1] := by
  change ((U : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = _
  rw [SpecialLinearGroup.coe_matrix_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.map_apply, U]

@[simp]
theorem coe_sigmaGL : (sigmaGL : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 2, 1] := by
  change ((sigma : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = _
  rw [SpecialLinearGroup.coe_matrix_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.map_apply, sigma]

@[simp]
theorem TGL_det : TGL.det.val = 1 := by
  simp [TGL, toRealGL]

@[simp]
theorem UGL_det : UGL.det.val = 1 := by
  simp [UGL, toRealGL]

@[simp]
theorem sigmaGL_det : sigmaGL.det.val = 1 := by
  simp [sigmaGL, toRealGL]

/-- The nonzero real scalar `-4`, bundled as a unit. -/
def negFourUnit : ℝˣ :=
  Units.mk0 (-4) (by norm_num)

@[simp]
theorem negFourUnit_val : (negFourUnit : ℝ) = -4 :=
  rfl

/-- The Fricke matrix squares to the scalar matrix `-4 I`. -/
theorem W4GL_sq :
    W4GL * W4GL = GeneralLinearGroup.scalar (Fin 2) negFourUnit := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [W4GL, negFourUnit, GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two]

/-- Matrix form of the projective conjugation relation: the scalar `-4` is exactly why the
identity is projective rather than an equality in `GL(2, ℝ)`. -/
theorem W4GL_TGL_W4GL :
    W4GL * TGL * W4GL =
      GeneralLinearGroup.scalar (Fin 2) negFourUnit * UGL := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [W4GL, coe_TGL, coe_UGL, negFourUnit, GeneralLinearGroup.scalar,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- The exact projective matrix identity underlying `U = W4 ∘ T ∘ W4`. -/
theorem W4_T_W4_projective :
    ProjGenLinGroup.mk (W4GL * TGL * W4GL) = ProjGenLinGroup.mk UGL := by
  rw [W4GL_TGL_W4GL, map_mul, ProjGenLinGroup.mk_scalar, one_mul]

/-- The Fricke class has order two in `PGL(2, ℝ)`. -/
@[simp]
theorem W4_projective_sq : (ProjGenLinGroup.mk W4GL) ^ 2 = 1 := by
  rw [pow_two, ← map_mul, W4GL_sq, ProjGenLinGroup.mk_scalar]

/-- The Fricke lift does not come from `GL(2, ℤ)`: an integral invertible matrix has determinant
`±1`, whereas this lift has determinant `4`. -/
theorem W4GL_not_integral :
    ¬ ∃ g : GL (Fin 2) ℤ,
      GeneralLinearGroup.map (Int.castRingHom ℝ) g = W4GL := by
  rintro ⟨g, hg⟩
  have hdet :
      ((Units.map (Int.castRingHom ℝ) g.det : ℝˣ) : ℝ) = 4 := by
    calc
      ((Units.map (Int.castRingHom ℝ) g.det : ℝˣ) : ℝ) =
          (GeneralLinearGroup.map (Int.castRingHom ℝ) g).det.val := by
        rw [GeneralLinearGroup.map_det]
      _ = W4GL.det.val := congrArg (fun A : GL (Fin 2) ℝ => A.det.val) hg
      _ = 4 := W4GL_det
  rcases Int.units_eq_one_or g.det with hdetOne | hdetNegOne
  · rw [hdetOne] at hdet
    norm_num at hdet
  · rw [hdetNegOne] at hdet
    norm_num at hdet

/-- The level-four Fricke transformation on the upper half-plane. -/
def W4 (z : UpperHalfPlane) : UpperHalfPlane :=
  W4GL • z

@[simp]
theorem W4_coe (z : UpperHalfPlane) :
    (W4 z : ℂ) = W4Complex z := by
  rw [W4, UpperHalfPlane.coe_smul_of_det_pos (by simp)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, W4GL, W4Complex]

/-- The complex Fricke formula is involutive away from its pole. -/
theorem W4Complex_involutive {z : ℂ} (hz : z ≠ 0) :
    W4Complex (W4Complex z) = z := by
  have hinner : (4 : ℂ) * (-1 / (4 * z)) = -1 / z := by
    field_simp [hz]
  rw [W4Complex, W4Complex, hinner]
  field_simp [hz]

/-- The Fricke transformation is an involution of the upper half-plane. -/
@[simp]
theorem W4_involutive (z : UpperHalfPlane) : W4 (W4 z) = z := by
  change W4GL • (W4GL • z) = z
  rw [← mul_smul, W4GL_sq, UpperHalfPlane.glScalar_smul]

/-- The projective conjugation identity as an equality of upper-half-plane actions. -/
theorem U_smul_eq_W4_T_W4 (z : UpperHalfPlane) :
    U • z = W4 (T • W4 z) := by
  change UGL • z = W4GL • (TGL • (W4GL • z))
  rw [← mul_smul, ← mul_smul, W4GL_TGL_W4GL, mul_smul,
    UpperHalfPlane.glScalar_smul]

end Modular

end

end MeyerProblem
