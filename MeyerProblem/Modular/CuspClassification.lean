import MeyerProblem.Modular.Cusps

/-!
# Exhaustive cusp classification for `Γ₀(4)`

Every rational projective point is represented by the first column `(a, c)` of a matrix in
`SL(2, ℤ)`.  Its `Γ₀(4)`-orbit is determined by the following exhaustive reduction:

* if `4 ∣ c`, multiplication by `g⁻¹` sends the cusp to `∞`;
* if `c` is odd, `S T^(d c) g⁻¹` sends it to `0`;
* if `2 ∣ c` but `4 ∤ c`, `sigma g⁻¹` sends it to `1 / 2`.

The divisibility of the reducers' lower-left entries is proved directly from parity and the
determinant-one equation.  No abstract cusp-classification presentation is assumed.
-/

namespace MeyerProblem

noncomputable section

open Matrix Matrix.SpecialLinearGroup OnePoint
open scoped MatrixGroups

namespace Modular

/-- Reducer used when the representing lower-left entry is divisible by four. -/
def infinityCuspReducer (g : SL(2, ℤ)) : SL(2, ℤ) :=
  g⁻¹

/-- Reducer used when the representing lower-left entry is odd. -/
def zeroCuspReducer (g : SL(2, ℤ)) : SL(2, ℤ) :=
  ModularGroup.S * T ^ (g 1 1 * g 1 0 : ℤ) * g⁻¹

/-- Reducer used when the representing lower-left entry is twice an odd integer. -/
def halfCuspReducer (g : SL(2, ℤ)) : SL(2, ℤ) :=
  sigma * g⁻¹

private theorem coe_inv_explicit (g : SL(2, ℤ)) :
    ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![g 1 1, -g 0 1; -g 1 0, g 0 0] := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem infinityCuspReducer_lowerLeft (g : SL(2, ℤ)) :
    infinityCuspReducer g 1 0 = -g 1 0 := by
  simp [infinityCuspReducer, Matrix.SpecialLinearGroup.SL2_inv_expl]

@[simp]
theorem zeroCuspReducer_lowerLeft (g : SL(2, ℤ)) :
    zeroCuspReducer g 1 0 = g 1 1 - (g 1 1 * g 1 0) * g 1 0 := by
  change
    ((ModularGroup.S * T ^ (g 1 1 * g 1 0 : ℤ) * g⁻¹ : SL(2, ℤ)) :
      Matrix (Fin 2) (Fin 2) ℤ) 1 0 = _
  rw [coe_mul, coe_mul, coe_T_zpow, coe_inv_explicit]
  change
    ((!![0, -1; 1, 0] * !![1, g 1 1 * g 1 0; 0, 1] *
      !![g 1 1, -g 0 1; -g 1 0, g 0 0] : Matrix (Fin 2) (Fin 2) ℤ) 1 0) = _
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp
  ring

@[simp]
theorem halfCuspReducer_lowerLeft (g : SL(2, ℤ)) :
    halfCuspReducer g 1 0 = 2 * g 1 1 - g 1 0 := by
  change
    ((sigma * g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = _
  rw [coe_mul, coe_sigma, coe_inv_explicit, Matrix.mul_fin_two]
  simp
  ring

private theorem determinant_entry (g : SL(2, ℤ)) :
    g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  rw [← Matrix.det_fin_two]
  exact Matrix.SpecialLinearGroup.det_coe g

theorem infinityCuspReducer_mem_Gamma0Four (g : SL(2, ℤ))
    (hc : (4 : ℤ) ∣ g 1 0) : infinityCuspReducer g ∈ Gamma0Four := by
  rw [mem_Gamma0Four_iff, infinityCuspReducer_lowerLeft]
  exact dvd_neg.mpr hc

theorem zeroCuspReducer_mem_Gamma0Four (g : SL(2, ℤ))
    (hc : ¬ (2 : ℤ) ∣ g 1 0) : zeroCuspReducer g ∈ Gamma0Four := by
  rw [mem_Gamma0Four_iff, zeroCuspReducer_lowerLeft]
  have hodd : Odd (g 1 0) :=
    Int.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])
  rcases odd_iff_exists_bit1.mp hodd with ⟨k, hk⟩
  refine ⟨-(g 1 1 * k * (k + 1)), ?_⟩
  rw [hk]
  ring

theorem halfCuspReducer_mem_Gamma0Four (g : SL(2, ℤ))
    (h2 : (2 : ℤ) ∣ g 1 0) (h4 : ¬ (4 : ℤ) ∣ g 1 0) :
    halfCuspReducer g ∈ Gamma0Four := by
  rcases h2 with ⟨k, hk⟩
  have hk2 : ¬ (2 : ℤ) ∣ k := by
    rintro ⟨l, hl⟩
    apply h4
    refine ⟨l, ?_⟩
    rw [hk, hl]
    ring
  have hd2 : ¬ (2 : ℤ) ∣ g 1 1 := by
    rintro ⟨l, hl⟩
    have htwo : (2 : ℤ) ∣ 1 := by
      refine ⟨g 0 0 * l - g 0 1 * k, ?_⟩
      calc
        1 = g 0 0 * g 1 1 - g 0 1 * g 1 0 := (determinant_entry g).symm
        _ = 2 * (g 0 0 * l - g 0 1 * k) := by rw [hk, hl]; ring
    norm_num at htwo
  have hkodd : Odd k := Int.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])
  have hdodd : Odd (g 1 1) := Int.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])
  rcases odd_iff_exists_bit1.mp hkodd with ⟨q, hq⟩
  rcases odd_iff_exists_bit1.mp hdodd with ⟨p, hp⟩
  rw [mem_Gamma0Four_iff, halfCuspReducer_lowerLeft]
  refine ⟨p - q, ?_⟩
  rw [hk, hq, hp]
  ring

private theorem toRealGL_mul (g h : SL(2, ℤ)) :
    toRealGL (g * h) = toRealGL g * toRealGL h := by
  apply GeneralLinearGroup.ext
  intro i j
  simp [toRealGL, Matrix.mul_apply]

private theorem T_zpow_smul_infinity (n : ℤ) :
    toRealGL (T ^ n) • (∞ : OnePoint ℝ) = ∞ := by
  rw [OnePoint.smul_infty_eq_ite]
  split
  · rfl
  · rename_i h
    exact (h (by
      change (((T ^ n : SL(2, ℤ)) 1 0 : ℤ) : ℝ) = 0
      simp)).elim

@[simp]
theorem infinityCuspReducer_smul (g : SL(2, ℤ)) :
    toRealGL (infinityCuspReducer g) •
        (toRealGL g • (∞ : OnePoint ℝ)) = infinityCusp := by
  calc
    _ = (toRealGL (infinityCuspReducer g) * toRealGL g) • (∞ : OnePoint ℝ) :=
      (mul_smul _ _ _).symm
    _ = toRealGL (infinityCuspReducer g * g) • (∞ : OnePoint ℝ) := by
      rw [toRealGL_mul]
    _ = infinityCusp := by
      rw [show infinityCuspReducer g * g = 1 by simp [infinityCuspReducer]]
      simpa [infinityCuspScaling, infinityCusp] using
        infinityCuspScaling_smul_infinity

@[simp]
theorem zeroCuspReducer_smul (g : SL(2, ℤ)) :
    toRealGL (zeroCuspReducer g) •
        (toRealGL g • (∞ : OnePoint ℝ)) = zeroCusp := by
  calc
    _ = (toRealGL (zeroCuspReducer g) * toRealGL g) • (∞ : OnePoint ℝ) :=
      (mul_smul _ _ _).symm
    _ = toRealGL (zeroCuspReducer g * g) • (∞ : OnePoint ℝ) := by
      rw [toRealGL_mul]
    _ = toRealGL (ModularGroup.S * T ^ (g 1 1 * g 1 0 : ℤ)) •
        (∞ : OnePoint ℝ) := by simp [zeroCuspReducer, mul_assoc]
    _ = toRealGL ModularGroup.S •
        (toRealGL (T ^ (g 1 1 * g 1 0 : ℤ)) • (∞ : OnePoint ℝ)) := by
      rw [toRealGL_mul, mul_smul]
    _ = toRealGL ModularGroup.S • (∞ : OnePoint ℝ) := by
      rw [T_zpow_smul_infinity]
    _ = zeroCusp := zeroCuspScaling_smul_infinity

@[simp]
theorem halfCuspReducer_smul (g : SL(2, ℤ)) :
    toRealGL (halfCuspReducer g) •
        (toRealGL g • (∞ : OnePoint ℝ)) = halfCusp := by
  calc
    _ = (toRealGL (halfCuspReducer g) * toRealGL g) • (∞ : OnePoint ℝ) :=
      (mul_smul _ _ _).symm
    _ = toRealGL (halfCuspReducer g * g) • (∞ : OnePoint ℝ) := by
      rw [toRealGL_mul]
    _ = toRealGL sigma • (∞ : OnePoint ℝ) := by
      simp [halfCuspReducer, mul_assoc]
    _ = halfCusp := halfCuspScaling_smul_infinity

/-- Exhaustive reduction of a cusp represented by an integral special-linear matrix. -/
theorem slCusp_classification (g : SL(2, ℤ)) :
    ∃ γ : SL(2, ℤ), γ ∈ Gamma0Four ∧
      (toRealGL γ • (toRealGL g • (∞ : OnePoint ℝ)) = infinityCusp ∨
        toRealGL γ • (toRealGL g • (∞ : OnePoint ℝ)) = zeroCusp ∨
          toRealGL γ • (toRealGL g • (∞ : OnePoint ℝ)) = halfCusp) := by
  by_cases h4 : (4 : ℤ) ∣ g 1 0
  · exact ⟨infinityCuspReducer g, infinityCuspReducer_mem_Gamma0Four g h4,
      Or.inl (infinityCuspReducer_smul g)⟩
  · by_cases h2 : (2 : ℤ) ∣ g 1 0
    · exact ⟨halfCuspReducer g, halfCuspReducer_mem_Gamma0Four g h2 h4,
        Or.inr (Or.inr (halfCuspReducer_smul g))⟩
    · exact ⟨zeroCuspReducer g, zeroCuspReducer_mem_Gamma0Four g h2,
        Or.inr (Or.inl (zeroCuspReducer_smul g))⟩

/-- Every cusp of the real image of `Γ₀(4)` is equivalent to one of the three concrete
representatives. -/
theorem cusp_classification {c : OnePoint ℝ}
    (hc : IsCusp c (Gamma0Four : Subgroup (GL (Fin 2) ℝ))) :
    ∃ γ : SL(2, ℤ), γ ∈ Gamma0Four ∧
      (toRealGL γ • c = infinityCusp ∨
        toRealGL γ • c = zeroCusp ∨ toRealGL γ • c = halfCusp) := by
  have hcSL : IsCusp c
      (MonoidHom.range (mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ)) :=
    (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
      (Gamma0Four : Subgroup (GL (Fin 2) ℝ))).mp hc
  rw [isCusp_SL2Z_iff'] at hcSL
  rcases hcSL with ⟨g, rfl⟩
  simpa only [show mapGL ℝ g = toRealGL g by rfl] using slCusp_classification g

/-- Set-valued form of the exhaustive classification. -/
theorem cusp_classification_mem_representatives {c : OnePoint ℝ}
    (hc : IsCusp c (Gamma0Four : Subgroup (GL (Fin 2) ℝ))) :
    ∃ γ : SL(2, ℤ), γ ∈ Gamma0Four ∧
      toRealGL γ • c ∈ concreteCuspRepresentatives := by
  obtain ⟨γ, hγ, hInf | h0 | hhalf⟩ := cusp_classification hc
  · exact ⟨γ, hγ, hInf ▸ infinityCusp_mem_concreteCuspRepresentatives⟩
  · exact ⟨γ, hγ, h0 ▸ zeroCusp_mem_concreteCuspRepresentatives⟩
  · exact ⟨γ, hγ, hhalf ▸ halfCusp_mem_concreteCuspRepresentatives⟩

/-- Generic reduction principle: a `Γ₀(4)`-invariant cusp property need only be checked at
`∞`, `0`, and `1 / 2`.  This is the form used to reduce boundedness or vanishing obligations. -/
theorem cusp_property_of_three_representatives (P : OnePoint ℝ → Prop)
    (hP : ∀ (γ : SL(2, ℤ)), γ ∈ Gamma0Four → ∀ c,
      P (toRealGL γ • c) ↔ P c)
    (hInf : P infinityCusp) (h0 : P zeroCusp) (hhalf : P halfCusp)
    {c : OnePoint ℝ} (hc : IsCusp c (Gamma0Four : Subgroup (GL (Fin 2) ℝ))) : P c := by
  obtain ⟨γ, hγ, hInf' | h0' | hhalf'⟩ := cusp_classification hc
  · exact (hP γ hγ c).mp (hInf' ▸ hInf)
  · exact (hP γ hγ c).mp (h0' ▸ h0)
  · exact (hP γ hγ c).mp (hhalf' ▸ hhalf)

end Modular

end


end MeyerProblem
