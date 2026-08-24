import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.Cusps
import MeyerProblem.Appendix.ThetaGroup

/-!
# Geometry of the theta group

This module supplies unconditional geometric facts for the optional theta-group appendix.  In
particular, orbit reduction is proved directly inside the concrete subgroup
`closure {S, T ^ 2}`: among the bottom rows occurring in the subgroup we minimize `|cz+d|^2`,
then use an even translation to put the real part in `[-1, 1]`.  Maximality of the imaginary
part and closure under `S` force `|z| >= 1`.

The resulting theorem is the covering half of the closed-fundamental-domain statement.  No
quotient or certificate predicate is introduced.  A small three-state normal form for cosets is
also provided, together with a two-dimensional iterated hyperbolic-area computation.
-/

namespace MeyerProblem.Appendix

noncomputable section

open Complex Filter Matrix Matrix.SpecialLinearGroup MeasureTheory Set
open scoped MatrixGroups _root_.Modular UpperHalfPlane

/-! ## Induction and a finite coset normal form -/

/-- Induction on an element of the concrete theta group, exposing precisely the two generators.
This is often more convenient than unfolding `Subgroup.closure` at each use. -/
@[elab_as_elim]
theorem ThetaGroup.induction_on {P : SL(2, ℤ) → Prop} (gamma : SL(2, ℤ))
    (hgamma : gamma ∈ ThetaGroup)
    (hS : P ModularGroup.S) (hT : P (Modular.T ^ 2)) (hone : P 1)
    (hmul : ∀ a b, P a → P b → P (a * b))
    (hinv : ∀ a, P a → P a⁻¹) : P gamma := by
  change gamma ∈ Subgroup.closure thetaGenerators at hgamma
  exact Subgroup.closure_induction (p := fun g _ ↦ P g)
    (fun g hg ↦ by
      simp only [thetaGenerators, mem_insert_iff, mem_singleton_iff] at hg
      rcases hg with rfl | rfl
      · exact hS
      · exact hT)
    hone (fun x y _ _ hx hy ↦ hmul x y hx hy) (fun x _ hx ↦ hinv x hx) hgamma

/-- Three representatives for the right cosets needed by the elementary theta-group normal
form.  They are `1`, `T`, and `S*T`. -/
def thetaRightCosetRepresentative : Fin 3 → SL(2, ℤ)
  | 0 => 1
  | 1 => Modular.T
  | 2 => ModularGroup.S * Modular.T

/-- The zeroth right-coset representative is the identity. -/
@[simp] theorem thetaRightCosetRepresentative_zero :
    thetaRightCosetRepresentative 0 = 1 := rfl

/-- The first right-coset representative is `T`. -/
@[simp] theorem thetaRightCosetRepresentative_one :
    thetaRightCosetRepresentative 1 = Modular.T := rfl

/-- The second right-coset representative is `S*T`. -/
@[simp] theorem thetaRightCosetRepresentative_two :
    thetaRightCosetRepresentative 2 = ModularGroup.S * Modular.T := rfl

/-- The correction word occurring when left multiplication by `T` fixes the third coset. -/
def thetaTSTCorrection : SL(2, ℤ) :=
  -(Modular.T ^ (-2 : ℤ) * ModularGroup.S)

/-- The correction word belongs to the concrete theta group. -/
theorem thetaTSTCorrection_mem : thetaTSTCorrection ∈ ThetaGroup := by
  rw [show thetaTSTCorrection = (-1 : SL(2, ℤ)) *
      (Modular.T ^ (-2 : ℤ) * ModularGroup.S) by simp [thetaTSTCorrection]]
  have hnegTwo : Modular.T ^ (-2 : ℤ) ∈ ThetaGroup := by
    rw [show (-2 : ℤ) = 2 * (-1) by norm_num, _root_.zpow_mul]
    exact ThetaGroup.zpow_mem T_sq_mem_ThetaGroup (-1)
  exact ThetaGroup.mul_mem negOne_mem_ThetaGroup <|
    ThetaGroup.mul_mem hnegTwo S_mem_ThetaGroup

/-- The matrix identity governing the third state of the coset normal form. -/
theorem T_mul_S_mul_T :
    Modular.T * (ModularGroup.S * Modular.T) =
      (ModularGroup.S * Modular.T) * thetaTSTCorrection := by
  decide

/-- The definitional identification used to feed determinant-one fixed matrices to the group
operations during `FixedDetMatrices.induction_on`. -/
private def fixedDetOneToSL (A : FixedDetMatrix (Fin 2) ℤ 1) : SL(2, ℤ) :=
  ⟨A.1, A.2⟩

@[simp]
private theorem fixedDetOneToSL_eq (A : SL(2, ℤ)) : fixedDetOneToSL A = A := by
  rfl

/-- Every integral determinant-one matrix has a three-state normal form `r*h`, with `h` in the
theta group and `r` one of `1`, `T`, `S*T`.  This usable finite coset decomposition is independent
of the stronger projective free-product theorem proved in `Appendix.ThetaOrbifold`. -/
theorem exists_thetaRightCosetRepresentative (gamma : SL(2, ℤ)) :
    ∃ r : Fin 3, ∃ h : SL(2, ℤ), h ∈ ThetaGroup ∧
      gamma = thetaRightCosetRepresentative r * h := by
  induction gamma using (FixedDetMatrices.induction_on one_ne_zero) with
  | h0 A hc ha _ hbound =>
      rw [FixedDetMatrices.reps_one_id A hc ha hbound]
      exact ⟨0, 1, ThetaGroup.one_mem, by simp⟩
  | hS B ih =>
      change ∃ r : Fin 3, ∃ h : SL(2, ℤ), h ∈ ThetaGroup ∧
        ModularGroup.S * fixedDetOneToSL B =
          thetaRightCosetRepresentative r * h
      obtain ⟨r, h, hh, rfl⟩ := ih
      fin_cases r
      · exact ⟨0, ModularGroup.S * h, ThetaGroup.mul_mem S_mem_ThetaGroup hh,
          by simp [fixedDetOneToSL_eq]⟩
      · exact ⟨2, h, hh, by simp [fixedDetOneToSL_eq, mul_assoc]⟩
      · refine ⟨1, (-1 : SL(2, ℤ)) * h, ThetaGroup.mul_mem negOne_mem_ThetaGroup hh, ?_⟩
        change ModularGroup.S * (ModularGroup.S * Modular.T * h) =
          Modular.T * ((-1 : SL(2, ℤ)) * h)
        rw [show ModularGroup.S * (ModularGroup.S * Modular.T * h) =
            (ModularGroup.S * ModularGroup.S) * Modular.T * h by group,
          show ModularGroup.S * ModularGroup.S = ModularGroup.S ^ 2 by simp [pow_two], S_sq]
        simp
  | hT B ih =>
      change ∃ r : Fin 3, ∃ h : SL(2, ℤ), h ∈ ThetaGroup ∧
        Modular.T * fixedDetOneToSL B =
          thetaRightCosetRepresentative r * h
      obtain ⟨r, h, hh, rfl⟩ := ih
      fin_cases r
      · exact ⟨1, h, hh, by simp [fixedDetOneToSL_eq]⟩
      · refine ⟨0, Modular.T ^ 2 * h, ThetaGroup.mul_mem T_sq_mem_ThetaGroup hh, ?_⟩
        simp [fixedDetOneToSL_eq, pow_two, mul_assoc]
      · refine ⟨2, thetaTSTCorrection * h,
          ThetaGroup.mul_mem thetaTSTCorrection_mem hh, ?_⟩
        change Modular.T * (ModularGroup.S * Modular.T * h) =
          (ModularGroup.S * Modular.T) * (thetaTSTCorrection * h)
        rw [show Modular.T * (ModularGroup.S * Modular.T * h) =
            (Modular.T * (ModularGroup.S * Modular.T)) * h by group,
          T_mul_S_mul_T]
        simp [mul_assoc]

/-- The corresponding left-coset form, obtained by applying the right-coset normal form to the
inverse.  This orientation is the useful one for cusp orbits. -/
theorem exists_thetaLeftCosetRepresentative (gamma : SL(2, ℤ)) :
    ∃ r : Fin 3, ∃ h : SL(2, ℤ), h ∈ ThetaGroup ∧
      gamma = h * (thetaRightCosetRepresentative r)⁻¹ := by
  obtain ⟨r, h, hh, heq⟩ := exists_thetaRightCosetRepresentative gamma⁻¹
  refine ⟨r, h⁻¹, ThetaGroup.inv_mem hh, ?_⟩
  have hinv := congrArg Inv.inv heq
  simpa only [inv_inv, _root_.mul_inv_rev] using hinv

/-! ## The two rational cusp classes -/

/-- Reduction of an integral special-linear matrix modulo two. -/
def thetaReductionModTwo : SL(2, ℤ) →* SL(2, ZMod 2) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 2))

/-- Modulo two, the theta inversion generator has order two. -/
theorem thetaReductionModTwo_S_sq :
    thetaReductionModTwo ModularGroup.S * thetaReductionModTwo ModularGroup.S = 1 := by
  decide

/-- Modulo two, the inverse of `S` is again `S`. -/
@[simp]
theorem thetaReductionModTwo_S_inv :
    (thetaReductionModTwo ModularGroup.S)⁻¹ = thetaReductionModTwo ModularGroup.S := by
  decide

/-- The square of `T` reduces to the identity modulo two. -/
@[simp]
theorem thetaReductionModTwo_T_sq :
    thetaReductionModTwo (Modular.T ^ 2) = 1 := by
  decide

/-- The two-element mod-two subgroup consisting of the identity and the reduction of `S`. -/
def thetaParitySubgroup : Subgroup SL(2, ℤ) where
  carrier := {gamma | thetaReductionModTwo gamma = 1 ∨
    thetaReductionModTwo gamma = thetaReductionModTwo ModularGroup.S}
  one_mem' := Or.inl (map_one thetaReductionModTwo)
  mul_mem' {a b} ha hb := by
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · left; simp [ha, hb]
    · right; simp [ha, hb]
    · right; simp [ha, hb]
    · left
      rw [map_mul, ha, hb, thetaReductionModTwo_S_sq]
  inv_mem' {a} ha := by
    rcases ha with ha | ha
    · left; simp [ha]
    · right; simp [ha]

/-- Membership in the parity subgroup is the defining two-way reduction alternative. -/
@[simp]
theorem mem_thetaParitySubgroup (gamma : SL(2, ℤ)) :
    gamma ∈ thetaParitySubgroup ↔
      thetaReductionModTwo gamma = 1 ∨
        thetaReductionModTwo gamma = thetaReductionModTwo ModularGroup.S :=
  Iff.rfl

/-- Every theta-group word reduces modulo two either to the identity or to `S`. -/
theorem ThetaGroup_le_thetaParitySubgroup : ThetaGroup ≤ thetaParitySubgroup := by
  rw [ThetaGroup, Subgroup.closure_le]
  intro gamma hgamma
  simp only [thetaGenerators, mem_insert_iff, mem_singleton_iff] at hgamma
  rcases hgamma with rfl | rfl
  · exact (mem_thetaParitySubgroup ModularGroup.S).mpr (Or.inr rfl)
  · exact (mem_thetaParitySubgroup (Modular.T ^ 2)).mpr (Or.inl thetaReductionModTwo_T_sq)

/-- Orbit equivalence on the rational projective line under the concrete theta group. -/
def ThetaCuspEquivalent (x y : OnePoint ℚ) : Prop :=
  ∃ gamma : SL(2, ℤ), gamma ∈ ThetaGroup ∧
    Matrix.SpecialLinearGroup.mapGL ℚ gamma • x = y

/-- Theta-cusp equivalence is reflexive. -/
theorem ThetaCuspEquivalent.refl (x : OnePoint ℚ) : ThetaCuspEquivalent x x := by
  exact ⟨1, ThetaGroup.one_mem, by simp⟩

/-- Theta-cusp equivalence is symmetric. -/
theorem ThetaCuspEquivalent.symm {x y : OnePoint ℚ}
    (h : ThetaCuspEquivalent x y) : ThetaCuspEquivalent y x := by
  obtain ⟨gamma, hgamma, hxy⟩ := h
  refine ⟨gamma⁻¹, ThetaGroup.inv_mem hgamma, ?_⟩
  have := congrArg (fun w ↦ Matrix.SpecialLinearGroup.mapGL ℚ gamma⁻¹ • w) hxy
  simpa [map_inv, mul_smul] using this.symm

/-- Theta-cusp equivalence is transitive. -/
theorem ThetaCuspEquivalent.trans {x y z : OnePoint ℚ}
    (hxy : ThetaCuspEquivalent x y) (hyz : ThetaCuspEquivalent y z) :
    ThetaCuspEquivalent x z := by
  obtain ⟨gamma, hgamma, hxy⟩ := hxy
  obtain ⟨delta, hdelta, hyz⟩ := hyz
  refine ⟨delta * gamma, ThetaGroup.mul_mem hdelta hgamma, ?_⟩
  rw [map_mul, mul_smul, hxy, hyz]

/-- The inverse translation `T⁻¹` fixes the cusp at infinity. -/
@[simp]
theorem theta_T_inv_smul_infty :
    Matrix.SpecialLinearGroup.mapGL ℚ (Modular.T⁻¹) •
      (OnePoint.infty : OnePoint ℚ) = OnePoint.infty := by
  have hT : Modular.T⁻¹ =
      ⟨!![1, -1; 0, 1], by simp [Matrix.det_fin_two_of]⟩ := by
    apply Matrix.SpecialLinearGroup.ext
    rw [show Modular.T⁻¹ = Modular.T ^ (-1 : ℤ) by simp, Modular.coe_T_zpow]
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  rw [hT, OnePoint.smul_infty_eq_ite]
  have h10 : (Matrix.SpecialLinearGroup.mapGL ℚ
      (⟨!![1, -1; 0, 1], by simp [Matrix.det_fin_two_of]⟩ : SL(2, ℤ))) 1 0 = 0 := rfl
  rw [h10]
  simp

/-- The inverse of `S*T` sends the cusp at infinity to `-1`. -/
@[simp]
theorem theta_ST_inv_smul_infty :
    Matrix.SpecialLinearGroup.mapGL ℚ ((ModularGroup.S * Modular.T)⁻¹) •
      (OnePoint.infty : OnePoint ℚ) = (-1 : ℚ) := by
  have hST : (ModularGroup.S * Modular.T)⁻¹ =
      ⟨!![1, 1; -1, 0], by simp [Matrix.det_fin_two_of]⟩ := by
    have hTinv : Modular.T⁻¹ =
        ⟨!![1, -1; 0, 1], by simp [Matrix.det_fin_two_of]⟩ := by
      apply Matrix.SpecialLinearGroup.ext
      rw [show Modular.T⁻¹ = Modular.T ^ (-1 : ℤ) by simp, Modular.coe_T_zpow]
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num
    have hSinv : ModularGroup.S⁻¹ =
        ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two_of]⟩ := by
      apply Matrix.SpecialLinearGroup.ext
      rw [Matrix.SpecialLinearGroup.coe_inv]
      intro i j
      fin_cases i <;> fin_cases j <;>
        norm_num [ModularGroup.S, Matrix.adjugate_fin_two]
    rw [_root_.mul_inv_rev]
    rw [hTinv, hSinv]
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change (((!![1, -1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) *
      (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ)) i j) =
        (!![1, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Modular.T, ModularGroup.S, Matrix.SpecialLinearGroup.coe_inv,
        Matrix.SpecialLinearGroup.coe_mul, Matrix.adjugate_fin_two, Matrix.mul_apply]
  rw [hST, OnePoint.smul_infty_eq_ite]
  have h00 : (Matrix.SpecialLinearGroup.mapGL ℚ
      (⟨!![1, 1; -1, 0], by simp [Matrix.det_fin_two_of]⟩ : SL(2, ℤ))) 0 0 = 1 := rfl
  have h10 : (Matrix.SpecialLinearGroup.mapGL ℚ
      (⟨!![1, 1; -1, 0], by simp [Matrix.det_fin_two_of]⟩ : SL(2, ℤ))) 1 0 = -1 := rfl
  rw [h00, h10]
  norm_num

/-- Translation by `T⁻²` sends the rational cusp `1` to `-1`. -/
@[simp]
theorem theta_T_neg_two_smul_one :
    Matrix.SpecialLinearGroup.mapGL ℚ (Modular.T ^ (-2 : ℤ)) •
      (↑(1 : ℚ) : OnePoint ℚ) = (-1 : ℚ) := by
  have hT : Modular.T ^ (-2 : ℤ) =
      ⟨!![1, -2; 0, 1], by simp [Matrix.det_fin_two_of]⟩ := by
    apply Matrix.SpecialLinearGroup.ext
    rw [Modular.coe_T_zpow]
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  rw [hT]
  rw [OnePoint.smul_some_eq_ite]
  have h00 : (Matrix.SpecialLinearGroup.mapGL ℚ
      (⟨!![1, -2; 0, 1], by simp [Matrix.det_fin_two_of]⟩ : SL(2, ℤ))) 0 0 = 1 := rfl
  have h01 : (Matrix.SpecialLinearGroup.mapGL ℚ
      (⟨!![1, -2; 0, 1], by simp [Matrix.det_fin_two_of]⟩ : SL(2, ℤ))) 0 1 = -2 := rfl
  have h10 : (Matrix.SpecialLinearGroup.mapGL ℚ
      (⟨!![1, -2; 0, 1], by simp [Matrix.det_fin_two_of]⟩ : SL(2, ℤ))) 1 0 = 0 := rfl
  have h11 : (Matrix.SpecialLinearGroup.mapGL ℚ
      (⟨!![1, -2; 0, 1], by simp [Matrix.det_fin_two_of]⟩ : SL(2, ℤ))) 1 1 = 1 := rfl
  rw [h00, h01, h10, h11]
  norm_num

/-- Every rational cusp lies in the theta orbit of `∞` or of `1`. -/
theorem thetaCusp_equivalent_infty_or_one (c : OnePoint ℚ) :
    ThetaCuspEquivalent (OnePoint.infty : OnePoint ℚ) c ∨
      ThetaCuspEquivalent (↑(1 : ℚ) : OnePoint ℚ) c := by
  obtain ⟨gamma, hgamma⟩ := OnePoint.exists_mem_SL2 ℤ c
  obtain ⟨r, h, hh, heq⟩ := exists_thetaLeftCosetRepresentative gamma
  fin_cases r
  · left
    refine ⟨h, hh, ?_⟩
    simpa [heq, mul_smul] using hgamma
  · left
    refine ⟨h, hh, ?_⟩
    change gamma = h * Modular.T⁻¹ at heq
    rw [heq, map_mul, mul_smul, theta_T_inv_smul_infty] at hgamma
    exact hgamma
  · right
    refine ⟨h * Modular.T ^ (-2 : ℤ),
      ThetaGroup.mul_mem hh ?_, ?_⟩
    · rw [show (-2 : ℤ) = 2 * (-1) by norm_num, _root_.zpow_mul]
      exact ThetaGroup.zpow_mem T_sq_mem_ThetaGroup (-1)
    · rw [map_mul, mul_smul, theta_T_neg_two_smul_one]
      change gamma = h * (ModularGroup.S * Modular.T)⁻¹ at heq
      rw [heq, map_mul, mul_smul, theta_ST_inv_smul_infty] at hgamma
      exact hgamma

/-- The two displayed cusp representatives are in different theta-group orbits. -/
theorem not_ThetaCuspEquivalent_infty_one :
    ¬ ThetaCuspEquivalent (OnePoint.infty : OnePoint ℚ)
      (↑(1 : ℚ) : OnePoint ℚ) := by
  rintro ⟨gamma, hgamma, hact⟩
  have hparity := (mem_thetaParitySubgroup gamma).mp
    (ThetaGroup_le_thetaParitySubgroup hgamma)
  rw [OnePoint.smul_infty_eq_ite] at hact
  by_cases hc : ((gamma 1 0 : ℤ) : ℚ) = 0
  · simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix, hc] at hact
  · simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix, hc] at hact
    have heqQ : ((gamma 0 0 : ℤ) : ℚ) = gamma 1 0 := by
      exact (div_eq_one_iff_eq hc).mp hact
    have heqZ : gamma 0 0 = gamma 1 0 := by exact_mod_cast heqQ
    have heqmod : (gamma 0 0 : ZMod 2) = gamma 1 0 := congrArg ((↑) : ℤ → ZMod 2) heqZ
    rcases hparity with hI | hS
    · have ha0 := congr_fun₂ (congr_arg Subtype.val hI) 0 0
      have hc0 := congr_fun₂ (congr_arg Subtype.val hI) 1 0
      have ha : (gamma 0 0 : ZMod 2) = 1 := by
        simpa [thetaReductionModTwo, Matrix.SpecialLinearGroup.map_apply_coe] using ha0
      have hc' : (gamma 1 0 : ZMod 2) = 0 := by
        simpa [thetaReductionModTwo, Matrix.SpecialLinearGroup.map_apply_coe] using hc0
      rw [ha, hc'] at heqmod
      exact one_ne_zero heqmod
    · have ha0 := congr_fun₂ (congr_arg Subtype.val hS) 0 0
      have hc0 := congr_fun₂ (congr_arg Subtype.val hS) 1 0
      have ha : (gamma 0 0 : ZMod 2) = 0 :=
        ha0.trans (by decide)
      have hc' : (gamma 1 0 : ZMod 2) = 1 :=
        hc0.trans (by decide)
      rw [ha, hc'] at heqmod
      exact zero_ne_one heqmod

/-! ## Direct reduction to the closed theta region -/

/-- Bottom rows which are actually realized by elements of the concrete theta group. -/
def thetaBottomRows : Set (Fin 2 → ℤ) :=
  {p | ∃ gamma : SL(2, ℤ), gamma ∈ ThetaGroup ∧ gamma 1 = p}

/-- The identity row witnesses that the set of realized bottom rows is nonempty. -/
theorem thetaBottomRows_nonempty : thetaBottomRows.Nonempty := by
  refine ⟨![0, 1], 1, ThetaGroup.one_mem, ?_⟩
  ext i
  fin_cases i <;> simp

/-- Every bottom row realized by a determinant-one integral matrix is coprime. -/
theorem thetaBottomRows_coprime {p : Fin 2 → ℤ} (hp : p ∈ thetaBottomRows) :
    IsCoprime (p 0) (p 1) := by
  obtain ⟨gamma, -, rfl⟩ := hp
  exact ModularGroup.bottom_row_coprime gamma

/-- There is a theta-group element whose translate of `z` has maximal imaginary part among the
whole theta orbit.  This follows by minimizing the proper function `|cz+d|^2` on the nonempty set
of bottom rows realized by the subgroup. -/
theorem exists_max_im_ThetaGroup (z : UpperHalfPlane) :
    ∃ gamma : SL(2, ℤ), gamma ∈ ThetaGroup ∧
      ∀ gamma' : SL(2, ℤ), gamma' ∈ ThetaGroup →
        (gamma' • z).im ≤ (gamma • z).im := by
  obtain ⟨p, hp, hpmin⟩ :=
    (ModularGroup.tendsto_normSq_coprime_pair z).exists_within_forall_le
      thetaBottomRows_nonempty
  obtain ⟨gamma, hgamma, hrow⟩ := hp
  refine ⟨gamma, hgamma, fun gamma' hgamma' ↦ ?_⟩
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.im_smul_eq_div_normSq,
    div_le_div_iff_of_pos_left z.im_pos
      (UpperHalfPlane.normSq_denom_pos _ z.im_ne_zero)
      (UpperHalfPlane.normSq_denom_pos _ z.im_ne_zero)]
  have hmin := hpmin (gamma' 1) ⟨gamma', hgamma', rfl⟩
  simpa [ModularGroup.denom_apply, hrow] using hmin

/-- An even integral translate puts any real number in the closed interval `[-1,1]`. -/
theorem exists_even_translate_abs_le_one (x : ℝ) :
    ∃ n : ℤ, |x + 2 * n| ≤ 1 := by
  let n : ℤ := -⌊(x + 1) / 2⌋
  refine ⟨n, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hfloor := Int.floor_le ((x + 1) / 2)
    change -1 ≤ x + 2 * (n : ℝ)
    dsimp [n]
    push_cast
    linarith
  · have hfloor := Int.lt_floor_add_one ((x + 1) / 2)
    change x + 2 * (n : ℝ) ≤ 1
    dsimp [n]
    push_cast
    linarith

/-- **Closed theta-region reduction.** Every upper-half-plane point can be moved into
`|re z| <= 1`, `1 <= |z|` by an element of the concrete group `closure {S,T^2}`.  This is the
orbit-covering theorem required of a closed fundamental region. -/
theorem exists_ThetaGroup_smul_mem_thetaFundamentalDomain (z : UpperHalfPlane) :
    ∃ gamma : SL(2, ℤ), gamma ∈ ThetaGroup ∧
      gamma • z ∈ thetaFundamentalDomain := by
  obtain ⟨g, hg, hgmax⟩ := exists_max_im_ThetaGroup z
  obtain ⟨n, hn⟩ := exists_even_translate_abs_le_one (g • z).re
  let gamma := Modular.T ^ (2 * n : ℤ) * g
  have hTpow : Modular.T ^ (2 * n : ℤ) ∈ ThetaGroup := by
    rw [_root_.zpow_mul]
    exact ThetaGroup.zpow_mem T_sq_mem_ThetaGroup n
  have hgamma : gamma ∈ ThetaGroup := ThetaGroup.mul_mem hTpow hg
  refine ⟨gamma, hgamma, ?_⟩
  rw [mem_thetaFundamentalDomain]
  have hre : (gamma • z).re = (g • z).re + 2 * n := by
    have hact : gamma • z = Modular.T ^ (2 * n : ℤ) • (g • z) := by
      exact mul_smul _ _ _
    rw [hact]
    simpa [Modular.T] using
      (ModularGroup.re_T_zpow_smul (g • z) (2 * n : ℤ))
  have him : (gamma • z).im = (g • z).im := by
    have hact : gamma • z = Modular.T ^ (2 * n : ℤ) • (g • z) := by
      exact mul_smul _ _ _
    rw [hact]
    simpa [Modular.T] using
      (ModularGroup.im_T_zpow_smul (g • z) (2 * n : ℤ))
  refine ⟨by rw [hre]; exact hn, Complex.one_le_normSq_iff.mp ?_⟩
  by_contra hnorm
  have hlt : Complex.normSq (gamma • z : UpperHalfPlane) < 1 := lt_of_not_ge hnorm
  have himlt := ModularGroup.im_lt_im_S_smul hlt
  have hSgamma : ModularGroup.S * gamma ∈ ThetaGroup :=
    ThetaGroup.mul_mem S_mem_ThetaGroup hgamma
  have hmax := hgmax (ModularGroup.S * gamma) hSgamma
  rw [mul_smul] at hmax
  nlinarith

/-! ## Hyperbolic area -/

/-- The two-dimensional iterated hyperbolic-density integral over the interior of the classical
theta region.  For fixed real part `x`, the imaginary part ranges from the unit semicircle
`sqrt (1-x^2)` to infinity, and the density is `dy dx / y^2`. -/
def thetaFundamentalDomainHyperbolicArea : ℝ :=
  ∫ x in Ioo (-1 : ℝ) 1,
    ∫ y in Ioi (Real.sqrt (1 - x ^ 2)), y ^ (-2 : ℝ)

/-- The actual two-dimensional hyperbolic-area integral of the theta region is `pi`.  The proof
first evaluates the improper vertical integral and then invokes the checked Chebyshev integral
for the remaining horizontal integral. -/
theorem thetaFundamentalDomainHyperbolicArea_eq_pi :
    thetaFundamentalDomainHyperbolicArea = Real.pi := by
  unfold thetaFundamentalDomainHyperbolicArea
  have hinner : ∀ x ∈ Ioo (-1 : ℝ) 1,
      (∫ y in Ioi (Real.sqrt (1 - x ^ 2)), y ^ (-2 : ℝ)) =
        (Real.sqrt (1 - x ^ 2))⁻¹ := by
    intro x hx
    have hprod := mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
    have hs : 0 < 1 - x ^ 2 := by nlinarith
    have hc : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.2 hs
    have h := integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hc
    convert h using 1
    all_goals norm_num [Real.rpow_neg_one]
  rw [setIntegral_congr_fun measurableSet_Ioo hinner]
  rw [← integral_Ioc_eq_integral_Ioo]
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact thetaFundamentalDomain_area_integral

end

end MeyerProblem.Appendix
