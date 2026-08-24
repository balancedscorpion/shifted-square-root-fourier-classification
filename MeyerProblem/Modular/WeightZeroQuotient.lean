import MeyerProblem.Eta.GeneralizedProduct
import MeyerProblem.Modular.Cusps
import MeyerProblem.Series.AutomorphicSeries

/-!
# The weight-zero quotient

Dividing a shifted automorphic series by the generalized eta product removes both its real
weight and its translation phase.  This file records that cancellation exactly and promotes the
resulting `T`- and `U`-laws to invariance under `Gamma0(4)`.
-/

namespace MeyerProblem

noncomputable section

open Complex Set
open Matrix.SpecialLinearGroup
open scoped Manifold MatrixGroups

namespace Modular

variable {kappa theta : ℝ} {epsilon : ℂ}

/-- The eta-product Fricke map agrees with the one used for shifted automorphic series. -/
theorem eta_frickeFour_eq_series_W4 (z : UpperHalfPlane) :
    Eta.frickeFour z = MeyerProblem.W4 z := by
  apply UpperHalfPlane.ext
  simp only [Eta.frickeFour_coe, MeyerProblem.W4_coe]
  field_simp [z.ne_zero]

/-- The matrix-defined level-four Fricke action agrees with the series Fricke map. -/
theorem modular_W4_eq_series_W4 (z : UpperHalfPlane) :
    Modular.W4 z = MeyerProblem.W4 z := by
  apply UpperHalfPlane.ext
  rw [Modular.W4_coe]
  simp only [W4Complex, MeyerProblem.W4_coe]
  field_simp [z.ne_zero]

/-- The quotient of an automorphic series by the zero-free generalized eta product. -/
def weightZeroQuotient (f : AutomorphicSeries kappa theta epsilon)
    (z : UpperHalfPlane) : ℂ :=
  AutomorphicSeries.toFun f z / Eta.generalizedEtaProduct kappa theta z

@[simp]
theorem weightZeroQuotient_apply (f : AutomorphicSeries kappa theta epsilon)
    (z : UpperHalfPlane) :
    weightZeroQuotient f z =
      AutomorphicSeries.toFun f z / Eta.generalizedEtaProduct kappa theta z :=
  rfl

/-- The numerator, viewed on the upper-half-plane manifold, is holomorphic. -/
theorem mdifferentiable_automorphicSeries_toFun
    (f : AutomorphicSeries kappa theta epsilon) :
    MDiff (AutomorphicSeries.toFun f) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine AutomorphicSeries.differentiableOn_toComplexFun f |>.congr ?_
  intro z hz
  simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  exact (AutomorphicSeries.toComplexFun_coe f ⟨z, hz⟩).symm

/-- The weight-zero quotient is holomorphic because the eta product has no zeros. -/
theorem mdifferentiable_weightZeroQuotient
    (f : AutomorphicSeries kappa theta epsilon) :
    MDiff (weightZeroQuotient f) := by
  exact (mdifferentiable_automorphicSeries_toFun f).div
    (Eta.mdifferentiable_generalizedEtaProduct kappa theta)
    (Eta.generalizedEtaProduct_ne_zero kappa theta)

/-- Translation phases cancel in the quotient. -/
@[simp]
theorem weightZeroQuotient_T (f : AutomorphicSeries kappa theta epsilon)
    (z : UpperHalfPlane) :
    weightZeroQuotient f (T • z) = weightZeroQuotient f z := by
  rw [T_smul]
  unfold weightZeroQuotient
  rw [AutomorphicSeries.translate_one, Eta.generalizedEtaProduct_vadd_one]
  field_simp [Eta.generalizedEtaProduct_ne_zero]

/-- Period-one form of translation invariance on the complex-plane cusp chart. -/
theorem weightZeroQuotient_periodic_comp_ofComplex
    (f : AutomorphicSeries kappa theta epsilon) :
    Function.Periodic
      (weightZeroQuotient f ∘ UpperHalfPlane.ofComplex) 1 := by
  intro z
  by_cases hz : 0 < z.im
  · have hz' : 0 < (z + 1).im := by simpa using hz
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz,
      UpperHalfPlane.ofComplex_apply_of_im_pos hz']
    have harg :
        (⟨z + 1, hz'⟩ : UpperHalfPlane) =
          T • (⟨z, hz⟩ : UpperHalfPlane) := by
      rw [T_smul]
      apply UpperHalfPlane.ext
      simp only [UpperHalfPlane.coe_vadd]
      push_cast
      ring
    rw [harg, weightZeroQuotient_T]
  · have hzle : z.im ≤ 0 := le_of_not_gt hz
    have hzle' : (z + 1).im ≤ 0 := by simpa using hzle
    rw [Function.comp_apply, Function.comp_apply,
      UpperHalfPlane.ofComplex_apply_eq_of_im_nonpos hzle' hzle]

/-- The quotient retains only the Fricke eigenvalue. -/
@[simp]
theorem weightZeroQuotient_W4 (f : AutomorphicSeries kappa theta epsilon)
    (z : UpperHalfPlane) :
    weightZeroQuotient f (Modular.W4 z) = epsilon * weightZeroQuotient f z := by
  rw [modular_W4_eq_series_W4]
  unfold weightZeroQuotient
  rw [AutomorphicSeries.fricke, ← eta_frickeFour_eq_series_W4,
    Eta.generalizedEtaProduct_frickeFour]
  field_simp [Eta.generalizedEtaProduct_ne_zero,
    rightHalfPower_ne_zero (upperToRightHalfPlane_mem z) kappa]

/-- Under the sign condition, the quotient is invariant under the second level-four generator. -/
@[simp]
theorem weightZeroQuotient_U (f : AutomorphicSeries kappa theta epsilon)
    (hepsilon : epsilon ^ 2 = 1) (z : UpperHalfPlane) :
    weightZeroQuotient f (U • z) = weightZeroQuotient f z := by
  rw [U_smul_eq_W4_T_W4, weightZeroQuotient_W4,
    weightZeroQuotient_T, weightZeroQuotient_W4]
  rw [← mul_assoc, ← pow_two, hepsilon, one_mul]

/-- The quotient is invariant under every matrix in `Gamma0(4)`. -/
theorem weightZeroQuotient_invariant
    (f : AutomorphicSeries kappa theta epsilon) (hepsilon : epsilon ^ 2 = 1)
    (gamma : SL(2, ℤ)) (hgamma : gamma ∈ Gamma0Four) (z : UpperHalfPlane) :
    weightZeroQuotient f (gamma • z) = weightZeroQuotient f z := by
  exact invariant_under_Gamma0Four (weightZeroQuotient f)
    (weightZeroQuotient_T f) (weightZeroQuotient_U f hepsilon) gamma hgamma z

/-- A nonzero series automatically supplies the sign condition needed for full invariance. -/
theorem weightZeroQuotient_invariant_of_ne_zero
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (gamma : SL(2, ℤ)) (hgamma : gamma ∈ Gamma0Four) (z : UpperHalfPlane) :
    weightZeroQuotient f (gamma • z) = weightZeroQuotient f z := by
  exact weightZeroQuotient_invariant f
    (AutomorphicSeries.epsilon_sq_eq_one_of_ne_zero f hf) gamma hgamma z

/-- At the cusp `1 / 2`, the invariant quotient becomes genuinely period one after pullback by
the selected scaling matrix. -/
theorem weightZeroQuotient_halfCusp_vadd_one
    (f : AutomorphicSeries kappa theta epsilon) (hepsilon : epsilon ^ 2 = 1)
    (z : UpperHalfPlane) :
    halfCuspPullback (weightZeroQuotient f) ((1 : ℝ) +ᵥ z) =
      halfCuspPullback (weightZeroQuotient f) z := by
  exact halfCuspPullback_vadd_one_of_invariant (weightZeroQuotient f)
    (weightZeroQuotient_invariant f hepsilon) z

/-- Period-one form of the half-cusp quotient on the complex-plane cusp chart. -/
theorem weightZeroQuotient_halfCusp_periodic
    (f : AutomorphicSeries kappa theta epsilon) (hepsilon : epsilon ^ 2 = 1) :
    Function.Periodic
      (halfCuspPullback (weightZeroQuotient f) ∘ UpperHalfPlane.ofComplex) 1 := by
  exact halfCuspPullback_periodic_comp_ofComplex_of_invariant
    (weightZeroQuotient f) (weightZeroQuotient_invariant f hepsilon)

end Modular

end

end MeyerProblem
