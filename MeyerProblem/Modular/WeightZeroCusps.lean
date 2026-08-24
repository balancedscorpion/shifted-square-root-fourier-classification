import MeyerProblem.Eta.QExpansion
import MeyerProblem.Modular.WeightZeroQuotient
import Mathlib.NumberTheory.ModularForms.BoundedAtCusp

/-!
# The weight-zero quotient at the cusps infinity and zero

The common shifted exponential in an automorphic series and the generalized eta product cancels
exactly.  The resulting quotient therefore has an ordinary period-one expansion at infinity.
The Fricke law transfers boundedness from infinity to the cusp zero.
-/

namespace MeyerProblem

noncomputable section

open Complex Filter Function Set
open Matrix Matrix.SpecialLinearGroup
open OnePoint
open scoped Manifold MatrixGroups Real Topology

namespace Modular

variable {kappa theta : ℝ} {epsilon : ℂ}

/-- The ordinary period-one series left after removing the shifted leading exponential. -/
def normalizedAutomorphicTail (f : AutomorphicSeries kappa theta epsilon)
    (z : UpperHalfPlane) : ℂ :=
  ShiftedQSeries.onUpperHalfPlane f.1 0 z

@[simp]
theorem normalizedAutomorphicTail_apply
    (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) :
    normalizedAutomorphicTail f z =
      ShiftedQSeries.sum (AutomorphicSeries.coeff f) 0 (z : ℂ) :=
  rfl

/-- The normalized numerator is genuinely period one. -/
theorem normalizedAutomorphicTail_periodic
    (f : AutomorphicSeries kappa theta epsilon) :
    Function.Periodic
      (normalizedAutomorphicTail f ∘ UpperHalfPlane.ofComplex) 1 :=
  ShiftedQSeries.periodic_comp_ofComplex_zero f.1

/-- The normalized numerator is holomorphic. -/
theorem mdifferentiable_normalizedAutomorphicTail
    (f : AutomorphicSeries kappa theta epsilon) :
    MDiff (normalizedAutomorphicTail f) :=
  ShiftedQSeries.mdifferentiable_zero f.1

/-- The normalized numerator is bounded high in the half-plane. -/
theorem isBoundedAtImInfty_normalizedAutomorphicTail
    (f : AutomorphicSeries kappa theta epsilon) :
    UpperHalfPlane.IsBoundedAtImInfty (normalizedAutomorphicTail f) :=
  ShiftedQSeries.isBoundedAtImInfty_zero f.1

/-- Its cusp function is analytic at the origin. -/
theorem analyticAt_cuspFunction_normalizedAutomorphicTail
    (f : AutomorphicSeries kappa theta epsilon) :
    AnalyticAt ℂ
      (UpperHalfPlane.cuspFunction 1 (normalizedAutomorphicTail f)) 0 :=
  ShiftedQSeries.analyticAt_cuspFunction_zero f.1

/-- The normalized numerator tends to its constant coefficient at infinity. -/
theorem tendsto_normalizedAutomorphicTail_atImInfty
    (f : AutomorphicSeries kappa theta epsilon) :
    Tendsto (normalizedAutomorphicTail f) UpperHalfPlane.atImInfty
      (nhds (AutomorphicSeries.coeff f 0)) := by
  have hlimit :=
    (analyticAt_cuspFunction_normalizedAutomorphicTail f).continuousAt.tendsto.comp
      (UpperHalfPlane.qParam_tendsto_atImInfty one_pos)
  have hfun :
      (fun z : UpperHalfPlane ↦
        UpperHalfPlane.cuspFunction 1 (normalizedAutomorphicTail f)
          (Function.Periodic.qParam 1 (z : ℂ))) =
        normalizedAutomorphicTail f := by
    funext z
    exact UpperHalfPlane.eq_cuspFunction z one_ne_zero
      (normalizedAutomorphicTail_periodic f)
  change Tendsto
    (fun z : UpperHalfPlane ↦
      UpperHalfPlane.cuspFunction 1 (normalizedAutomorphicTail f)
        (Function.Periodic.qParam 1 (z : ℂ)))
    UpperHalfPlane.atImInfty
    (nhds (UpperHalfPlane.cuspFunction 1 (normalizedAutomorphicTail f) 0)) at hlimit
  rw [hfun] at hlimit
  have hzero :
      UpperHalfPlane.cuspFunction 1 (normalizedAutomorphicTail f) 0 =
        AutomorphicSeries.coeff f 0 := by
    have hcoeff := ShiftedQSeries.qExpansion_coeff_unshifted f.1 0
    change UpperHalfPlane.cuspFunction 1
      (ShiftedQSeries.onUpperHalfPlane f.1 0) 0 = f.1.val 0
    simpa only [UpperHalfPlane.qExpansion_coeff, Nat.factorial_zero, Nat.cast_one,
      inv_one, one_mul, iteratedDeriv_zero] using hcoeff.symm
  rw [hzero] at hlimit
  exact hlimit

/-- Exact cancellation of the common shifted exponential. -/
theorem weightZeroQuotient_eq_normalizedTail_div
    (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) :
    weightZeroQuotient f z =
      normalizedAutomorphicTail f z / Eta.generalizedEtaTail kappa theta z := by
  unfold weightZeroQuotient normalizedAutomorphicTail
  change ShiftedQSeries.sum (AutomorphicSeries.coeff f) theta (z : ℂ) /
      Eta.generalizedEtaProduct kappa theta z =
    ShiftedQSeries.sum (AutomorphicSeries.coeff f) 0 (z : ℂ) /
      Eta.generalizedEtaTail kappa theta z
  rw [ShiftedQSeries.sum_eq_exp_mul_sum_zero,
    Eta.generalizedEtaProduct_eq_leading_mul_tail]
  rw [Eta.generalizedEtaTail_apply]
  field_simp [Complex.exp_ne_zero, Eta.generalizedEtaTailOn_ne_zero]

/-- The quotient tends to the numerator's constant coefficient at infinity. -/
theorem tendsto_weightZeroQuotient_atImInfty
    (f : AutomorphicSeries kappa theta epsilon) :
    Tendsto (weightZeroQuotient f) UpperHalfPlane.atImInfty
      (nhds (AutomorphicSeries.coeff f 0)) := by
  have h := (tendsto_normalizedAutomorphicTail_atImInfty f).div
    (Eta.tendsto_generalizedEtaTail_atImInfty kappa theta) one_ne_zero
  simp only [div_one] at h
  refine h.congr' ?_
  exact Filter.Eventually.of_forall fun z ↦
    (weightZeroQuotient_eq_normalizedTail_div f z).symm

/-- In particular, the quotient is bounded at infinity. -/
theorem isBoundedAtImInfty_weightZeroQuotient
    (f : AutomorphicSeries kappa theta epsilon) :
    UpperHalfPlane.IsBoundedAtImInfty (weightZeroQuotient f) := by
  unfold UpperHalfPlane.IsBoundedAtImInfty Filter.BoundedAtFilter
  exact (tendsto_weightZeroQuotient_atImInfty f).isBigO_one ℝ

/-- The period-one quotient has a removable cusp singularity at infinity. -/
theorem analyticAt_cuspFunction_weightZeroQuotient
    (f : AutomorphicSeries kappa theta epsilon) :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (weightZeroQuotient f)) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
    (weightZeroQuotient_periodic_comp_ofComplex f)
    (mdifferentiable_weightZeroQuotient f)
    (isBoundedAtImInfty_weightZeroQuotient f)

/-- The value of the extended cusp function at infinity is the numerator's constant term. -/
@[simp]
theorem cuspFunction_weightZeroQuotient_zero
    (f : AutomorphicSeries kappa theta epsilon) :
    UpperHalfPlane.cuspFunction 1 (weightZeroQuotient f) 0 =
      AutomorphicSeries.coeff f 0 := by
  rw [UpperHalfPlane.cuspFunction_apply_zero one_pos
    (analyticAt_cuspFunction_weightZeroQuotient f)
    (weightZeroQuotient_periodic_comp_ofComplex f)]
  exact (tendsto_weightZeroQuotient_atImInfty f).limUnder_eq

/-- Scaling an upper-half-plane point by one quarter. -/
def quarter (z : UpperHalfPlane) : UpperHalfPlane :=
  ⟨(z : ℂ) / 4, by simpa [Complex.div_im] using div_pos z.im_pos (by norm_num : (0 : ℝ) < 4)⟩

@[simp]
theorem quarter_coe (z : UpperHalfPlane) : (quarter z : ℂ) = (z : ℂ) / 4 :=
  rfl

@[simp]
theorem quarter_im (z : UpperHalfPlane) : (quarter z).im = z.im / 4 := by
  simp [quarter]

/-- Quarter-scaling preserves approach to the infinite cusp. -/
theorem tendsto_quarter_atImInfty :
    Tendsto quarter UpperHalfPlane.atImInfty UpperHalfPlane.atImInfty := by
  rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
  change Tendsto (fun z : UpperHalfPlane ↦ (quarter z).im)
    (comap UpperHalfPlane.im atTop) atTop
  have hbase : Tendsto (fun z : UpperHalfPlane ↦ z.im)
      (comap UpperHalfPlane.im atTop) atTop := Filter.tendsto_comap
  simpa only [quarter_im, div_eq_mul_inv, mul_comm] using
    hbase.const_mul_atTop (by norm_num : (0 : ℝ) < 4⁻¹)

/-- Inversion by `S` is Fricke inversion after quarter-scaling. -/
theorem modular_S_smul_eq_W4_quarter (z : UpperHalfPlane) :
    ModularGroup.S • z = Modular.W4 (quarter z) := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.modular_S_smul, Modular.W4_coe]
  simp only [W4Complex, quarter_coe]
  field_simp [z.ne_zero]

/-- The generalized eta product has normalized order exactly `theta` at infinity: after
dividing by its displayed shifted exponential, the remaining factor tends to one. -/
theorem phi_at_infty (kappa theta : ℝ) :
    Tendsto
      (fun z : UpperHalfPlane ↦
        Eta.generalizedEtaProduct kappa theta z /
          Complex.exp
            (2 * (Real.pi : ℂ) * Complex.I * theta * (z : ℂ)))
      UpperHalfPlane.atImInfty (nhds 1) := by
  have h := Eta.tendsto_generalizedEtaTail_atImInfty kappa theta
  refine h.congr' (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only
  symm
  rw [Eta.generalizedEtaProduct_eq_leading_mul_tail]
  field_simp [Complex.exp_ne_zero]
  rfl

/-- The generalized eta product also has normalized order exactly `theta` at zero.  The chosen
width-four scaling is `S`; after removing the Fricke weight and the shifted exponential evaluated
at `z / 4`, its normalized factor tends to one. -/
theorem phi_at_zero (kappa theta : ℝ) :
    Tendsto
      (fun z : UpperHalfPlane ↦
        Eta.generalizedEtaProduct kappa theta (ModularGroup.S • z) /
          (rightHalfPower (upperToRightHalfPlane (quarter z)) kappa *
            Complex.exp
              (2 * (Real.pi : ℂ) * Complex.I * theta * (quarter z : ℂ))))
      UpperHalfPlane.atImInfty (nhds 1) := by
  have h :=
    (Eta.tendsto_generalizedEtaTail_atImInfty kappa theta).comp
      tendsto_quarter_atImInfty
  refine h.congr' (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [Function.comp_apply]
  symm
  rw [modular_S_smul_eq_W4_quarter, modular_W4_eq_series_W4,
    ← eta_frickeFour_eq_series_W4, Eta.generalizedEtaProduct_frickeFour,
    Eta.generalizedEtaProduct_eq_leading_mul_tail]
  have ha : rightHalfPower (upperToRightHalfPlane (quarter z)) kappa ≠ 0 :=
    rightHalfPower_ne_zero (upperToRightHalfPlane_mem (quarter z)) kappa
  have hb : Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * theta * (quarter z : ℂ)) ≠ 0 :=
    Complex.exp_ne_zero _
  rw [Eta.generalizedEtaTail_apply]
  field_simp [ha, hb]

/-- The weight-zero quotient pulled back by the scaling matrix at zero. -/
def zeroCuspQuotientPullback (f : AutomorphicSeries kappa theta epsilon)
    (z : UpperHalfPlane) : ℂ :=
  weightZeroQuotient f (ModularGroup.S • z)

@[simp]
theorem zeroCuspQuotientPullback_apply
    (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) :
    zeroCuspQuotientPullback f z =
      weightZeroQuotient f (ModularGroup.S • z) :=
  rfl

/-- The zero-cusp pullback has a finite limit, obtained from the Fricke law. -/
theorem tendsto_zeroCuspQuotientPullback_atImInfty
    (f : AutomorphicSeries kappa theta epsilon) :
    Tendsto (zeroCuspQuotientPullback f) UpperHalfPlane.atImInfty
      (nhds (epsilon * AutomorphicSeries.coeff f 0)) := by
  have hepsilon : Tendsto (fun _ : UpperHalfPlane ↦ epsilon)
      UpperHalfPlane.atImInfty (nhds epsilon) := tendsto_const_nhds
  have h := hepsilon.mul
    ((tendsto_weightZeroQuotient_atImInfty f).comp tendsto_quarter_atImInfty)
  refine h.congr' ?_
  exact Filter.Eventually.of_forall fun z ↦ by
    rw [zeroCuspQuotientPullback, modular_S_smul_eq_W4_quarter,
      weightZeroQuotient_W4]
    rfl

/-- The pullback to the cusp zero is bounded, transferred from infinity by `W4`. -/
theorem isBoundedAtImInfty_weightZeroQuotient_comp_S
    (f : AutomorphicSeries kappa theta epsilon) :
    UpperHalfPlane.IsBoundedAtImInfty
      (fun z ↦ weightZeroQuotient f (ModularGroup.S • z)) := by
  have hbounded : UpperHalfPlane.IsBoundedAtImInfty
      (fun z ↦ weightZeroQuotient f (quarter z)) := by
    have hcomp := (isBoundedAtImInfty_weightZeroQuotient f).comp_tendsto
      tendsto_quarter_atImInfty
    unfold UpperHalfPlane.IsBoundedAtImInfty Filter.BoundedAtFilter
    apply hcomp.congr'
    · exact Filter.Eventually.of_forall fun _ ↦ rfl
    · exact Filter.Eventually.of_forall fun _ ↦ rfl
  unfold UpperHalfPlane.IsBoundedAtImInfty Filter.BoundedAtFilter at hbounded ⊢
  have hscalar := hbounded.const_mul_left epsilon
  apply hscalar.congr'
  · filter_upwards [] with z
    rw [modular_S_smul_eq_W4_quarter, weightZeroQuotient_W4]
  · exact Filter.Eventually.of_forall fun _ ↦ rfl

/-- The zero-cusp pullback is holomorphic. -/
theorem mdifferentiable_zeroCuspQuotientPullback
    (f : AutomorphicSeries kappa theta epsilon) :
    MDiff (zeroCuspQuotientPullback f) := by
  exact (mdifferentiable_weightZeroQuotient f).comp
    (UpperHalfPlane.mdifferentiable_smul (by simp))

/-- Matrix identity expressing a width-four translation in the zero-cusp chart. -/
theorem S_mul_T_pow_four_eq_U_mul_S :
    ModularGroup.S * T ^ (4 : ℕ) = U * ModularGroup.S := by
  calc
    ModularGroup.S * T ^ (4 : ℕ) =
        (ModularGroup.S * T ^ (4 : ℕ) * ModularGroup.S⁻¹) * ModularGroup.S := by
      group
    _ = U * ModularGroup.S := by rw [U_eq_S_T_four_S_inv]

/-- Under the sign condition, the zero-cusp pullback has its exact width-four period. -/
theorem zeroCuspQuotientPullback_vadd_four
    (f : AutomorphicSeries kappa theta epsilon) (hepsilon : epsilon ^ 2 = 1)
    (z : UpperHalfPlane) :
    zeroCuspQuotientPullback f ((4 : ℝ) +ᵥ z) =
      zeroCuspQuotientPullback f z := by
  have htranslate : T ^ (4 : ℕ) • z = (4 : ℝ) +ᵥ z := by
    convert UpperHalfPlane.modular_T_zpow_smul z (4 : ℤ) using 1 <;>
      norm_num [T]
  rw [← htranslate]
  unfold zeroCuspQuotientPullback
  rw [← mul_smul, S_mul_T_pow_four_eq_U_mul_S, mul_smul,
    weightZeroQuotient_U f hepsilon]

/-- Width-four periodicity of the zero-cusp chart on the complex plane. -/
theorem zeroCuspQuotientPullback_periodic
    (f : AutomorphicSeries kappa theta epsilon) (hepsilon : epsilon ^ 2 = 1) :
    Function.Periodic
      (zeroCuspQuotientPullback f ∘ UpperHalfPlane.ofComplex) 4 := by
  intro z
  by_cases hz : 0 < z.im
  · have hz' : 0 < (z + 4).im := by simpa using hz
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz,
      UpperHalfPlane.ofComplex_apply_of_im_pos hz']
    have harg :
        (⟨z + 4, hz'⟩ : UpperHalfPlane) =
          (4 : ℝ) +ᵥ (⟨z, hz⟩ : UpperHalfPlane) := by
      apply UpperHalfPlane.ext
      simp only [UpperHalfPlane.coe_vadd]
      push_cast
      ring
    rw [harg, zeroCuspQuotientPullback_vadd_four f hepsilon]
  · have hzle : z.im ≤ 0 := le_of_not_gt hz
    have hzle' : (z + 4).im ≤ 0 := by simpa using hzle
    rw [Function.comp_apply, Function.comp_apply,
      UpperHalfPlane.ofComplex_apply_eq_of_im_nonpos hzle' hzle]

/-- The quotient extends holomorphically across the cusp zero in its width-four chart. -/
theorem analyticAt_cuspFunction_zeroCuspQuotientPullback
    (f : AutomorphicSeries kappa theta epsilon) (hepsilon : epsilon ^ 2 = 1) :
    AnalyticAt ℂ
      (UpperHalfPlane.cuspFunction 4 (zeroCuspQuotientPullback f)) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero (by norm_num)
    (zeroCuspQuotientPullback_periodic f hepsilon)
    (mdifferentiable_zeroCuspQuotientPullback f)
    (by
      change UpperHalfPlane.IsBoundedAtImInfty
        (fun z ↦ weightZeroQuotient f (ModularGroup.S • z))
      exact isBoundedAtImInfty_weightZeroQuotient_comp_S f)

/-- Intrinsic boundedness of the quotient at the infinite cusp. -/
theorem weightZeroQuotient_isBoundedAt_infinity
    (f : AutomorphicSeries kappa theta epsilon) :
    OnePoint.IsBoundedAt infinityCusp (weightZeroQuotient f) 0 := by
  unfold infinityCusp
  rw [OnePoint.isBoundedAt_infty_iff]
  exact isBoundedAtImInfty_weightZeroQuotient f

/-- Intrinsic boundedness of the quotient at the cusp zero. -/
theorem weightZeroQuotient_isBoundedAt_zero
    (f : AutomorphicSeries kappa theta epsilon) :
    OnePoint.IsBoundedAt zeroCusp (weightZeroQuotient f) 0 := by
  have hc : IsCusp zeroCusp 𝒮ℒ := by
    rw [isCusp_SL2Z_iff]
    exact ⟨((0 : ℚ) : OnePoint ℚ), by norm_num [zeroCusp]⟩
  rw [OnePoint.isBoundedAt_iff_exists_SL2Z hc]
  refine ⟨ModularGroup.S, ?_, ?_⟩
  · change mapGL ℝ ModularGroup.S • (∞ : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ)
    rw [OnePoint.smul_infty_eq_ite]
    have h10 : ((mapGL ℝ ModularGroup.S : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 := by
      change ((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).map
        (Int.castRingHom ℝ)) 1 0 = 1
      norm_num
    have h00 : ((mapGL ℝ ModularGroup.S : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 := by
      change ((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).map
        (Int.castRingHom ℝ)) 0 0 = 0
      norm_num
    rw [h10, h00]
    norm_num
  have h := isBoundedAtImInfty_weightZeroQuotient_comp_S f
  convert h using 1
  funext z
  simp only [ModularForm.SL_slash_def, neg_zero, zpow_zero, mul_one]

end Modular

end

end MeyerProblem
