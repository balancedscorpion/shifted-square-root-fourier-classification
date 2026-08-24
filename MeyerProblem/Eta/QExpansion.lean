import MeyerProblem.Eta.GeneralizedProduct
import Mathlib.NumberTheory.ModularForms.QExpansion

/-!
# The shifted q-expansion of the generalized eta product

The leading factor of `generalizedEtaProduct` is `exp (2 * π * I * θ * z)`.  The remaining
eta-product tail is genuinely period one.  This file proves that the tail is holomorphic and
bounded at the infinite cusp, and then uses mathlib's cusp-function Taylor expansion to define its
canonical coefficients.  Polynomial growth of those coefficients belongs to the later cusp-growth
argument; no growth hypothesis is hidden in their definition here.
-/

namespace MeyerProblem

noncomputable section

open Complex Filter Function Set
open scoped Manifold Real

namespace Eta

/-- A small function bundle used to keep q-expansion coefficient uniqueness elaboration
predictable. -/
private structure BundledEtaTail where
  toFun : UpperHalfPlane → ℂ

private instance : FunLike BundledEtaTail UpperHalfPlane ℂ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    simp_all

@[simp]
private theorem coe_bundledEtaTail (f : BundledEtaTail) :
    (f : UpperHalfPlane → ℂ) = f.toFun :=
  rfl

@[simp]
private theorem bundledEtaTail_apply (f : BundledEtaTail) (z : UpperHalfPlane) :
    f z = f.toFun z :=
  rfl

/-- The generalized eta tail as a function on the upper half-plane. -/
def generalizedEtaTail (kappa theta : ℝ) (z : UpperHalfPlane) : ℂ :=
  generalizedEtaTailOn kappa theta z

@[simp]
theorem generalizedEtaTail_apply (kappa theta : ℝ) (z : UpperHalfPlane) :
    generalizedEtaTail kappa theta z = generalizedEtaTailOn kappa theta (z : ℂ) :=
  rfl

/-- The logarithmic product tail is unchanged by every nonnegative integral translation. -/
theorem logProduct_add_nat (z : ℂ) (m : ℕ) :
    logProduct (z + m) = logProduct z := by
  unfold logProduct
  apply tsum_congr
  intro n
  congr 2
  rw [ModularForm.eta_q_eq_cexp, ModularForm.eta_q_eq_cexp]
  rw [show
      2 * (Real.pi : ℂ) * Complex.I * (n + 1) * (z + m) =
        (m * (n + 1) : ℕ) * (2 * (Real.pi : ℂ) * Complex.I) +
          2 * (Real.pi : ℂ) * Complex.I * (n + 1) * z by
      push_cast
      ring,
    Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]

/-- The normalized eta tail has exact period one on the complex upper half-plane. -/
theorem generalizedEtaTailOn_add_one (kappa theta : ℝ) (z : ℂ) :
    generalizedEtaTailOn kappa theta (z + 1) =
      generalizedEtaTailOn kappa theta z := by
  unfold generalizedEtaTailOn
  congr 1
  have h1 : logProduct (z + 1) = logProduct z := by
    simpa using logProduct_add_nat z 1
  have h2 : logProduct (2 * (z + 1)) = logProduct (2 * z) := by
    rw [show 2 * (z + 1) = 2 * z + (2 : ℕ) by push_cast; ring]
    exact logProduct_add_nat (2 * z) 2
  have h4 : logProduct (4 * (z + 1)) = logProduct (4 * z) := by
    rw [show 4 * (z + 1) = 4 * z + (4 : ℕ) by push_cast; ring]
    exact logProduct_add_nat (4 * z) 4
  rw [h1, h2, h4]

/-- Periodicity in the form expected by the cusp-function API. -/
theorem generalizedEtaTail_periodic_comp_ofComplex (kappa theta : ℝ) :
    Periodic (generalizedEtaTail kappa theta ∘ UpperHalfPlane.ofComplex) 1 := by
  intro z
  by_cases hz : 0 < z.im
  · have hz' : 0 < (z + 1).im := by simpa using hz
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz,
      UpperHalfPlane.ofComplex_apply_of_im_pos hz', generalizedEtaTail_apply]
    exact generalizedEtaTailOn_add_one kappa theta z
  · have hzle : z.im ≤ 0 := le_of_not_gt hz
    have hzle' : (z + 1).im ≤ 0 := by simpa using hzle
    rw [Function.comp_apply, Function.comp_apply,
      UpperHalfPlane.ofComplex_apply_eq_of_im_nonpos hzle' hzle]

/-- Holomorphy of the normalized eta tail. -/
theorem mdifferentiable_generalizedEtaTail (kappa theta : ℝ) :
    MDiff (generalizedEtaTail kappa theta) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hscale (c : ℝ) (hc : 0 < c) :
      DifferentiableOn ℂ (fun z : ℂ ↦ logProduct ((c : ℂ) * z))
        UpperHalfPlane.upperHalfPlaneSet := by
    exact differentiableOn_logProduct.comp
      (by fun_prop)
      (by
        intro z hz
        change 0 < (((c : ℂ) * z).im)
        simpa [Complex.mul_im] using mul_pos hc hz)
  have h1 : DifferentiableOn ℂ logProduct UpperHalfPlane.upperHalfPlaneSet :=
    differentiableOn_logProduct
  have h2 := hscale 2 (by norm_num)
  have h4 := hscale 4 (by norm_num)
  have hA : DifferentiableOn ℂ (fun _ : ℂ ↦ (exponentA kappa theta : ℂ))
      UpperHalfPlane.upperHalfPlaneSet := differentiableOn_const _
  have hB : DifferentiableOn ℂ (fun _ : ℂ ↦ (exponentB kappa theta : ℂ))
      UpperHalfPlane.upperHalfPlaneSet := differentiableOn_const _
  have hdiff : DifferentiableOn ℂ (generalizedEtaTailOn kappa theta)
      UpperHalfPlane.upperHalfPlaneSet := by
    unfold generalizedEtaTailOn
    exact (((hA.mul h1).add (hB.mul h2)).add (hA.mul h4)).cexp
  refine hdiff.congr ?_
  intro z hz
  simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz,
    generalizedEtaTail_apply]

/-- A convenient height above which every eta-product logarithm is controlled by a common
geometric majorant. -/
def etaTailHeight : ℝ := Real.log 2 / (2 * Real.pi)

theorem etaTailHeight_nonneg : 0 ≤ etaTailHeight := by
  exact div_nonneg (Real.log_nonneg (by norm_num)) (by positivity)

theorem etaTailHeight_pos : 0 < etaTailHeight := by
  exact div_pos (Real.log_pos (by norm_num)) (by positivity)

theorem norm_qParam_le_half {z : ℂ} (hz : etaTailHeight ≤ z.im) :
    ‖Function.Periodic.qParam 1 z‖ ≤ (1 / 2 : ℝ) := by
  rw [Function.Periodic.norm_qParam, div_one]
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
  apply Real.exp_le_exp.mpr
  have htwoPi : 0 < 2 * Real.pi := by positivity
  have hmul : Real.log 2 ≤ 2 * Real.pi * z.im := by
    have := (div_le_iff₀ htwoPi).mp hz
    simpa [etaTailHeight, mul_comm] using this
  calc
    -2 * Real.pi * z.im = -(2 * Real.pi * z.im) := by ring
    _ ≤ -Real.log 2 := neg_le_neg hmul
    _ = Real.log (1 / 2 : ℝ) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    _ ≤ Real.log (1 / 2 : ℝ) := le_rfl

/-- Uniform geometric bound for one logarithmic eta-product term high in the half-plane. -/
theorem norm_log_one_sub_eta_q_le (n : ℕ) {z : ℂ}
    (hz : etaTailHeight ≤ z.im) :
    ‖Complex.log (1 - ModularForm.eta_q n z)‖ ≤
      (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by
  have hq : ‖-ModularForm.eta_q n z‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    simp only [ModularForm.eta_q, norm_neg, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_qParam_le_half hz) _
  have hhalfPow : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 := by
    rw [pow_succ]
    have hpow : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hlog := Complex.norm_log_one_add_half_le_self
    (z := -ModularForm.eta_q n z) (hq.trans hhalfPow)
  simpa only [sub_eq_add_neg] using hlog.trans (mul_le_mul_of_nonneg_left hq (by norm_num))

/-- The common summable majorant for all logarithmic tails above `etaTailHeight`. -/
def logProductMajorant : ℝ :=
  ∑' n : ℕ, (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)

theorem summable_logProductMajorant :
    Summable (fun n : ℕ ↦ (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) := by
  exact ((summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).comp_injective
    Nat.succ_injective).mul_left (3 / 2 : ℝ)

theorem logProductMajorant_nonneg : 0 ≤ logProductMajorant := by
  exact tsum_nonneg fun _ ↦ mul_nonneg (by norm_num) (by positivity)

/-- Uniform norm bound for the logarithmic eta tail high in the half-plane. -/
theorem norm_logProduct_le {z : ℂ} (hz : etaTailHeight ≤ z.im) :
    ‖logProduct z‖ ≤ logProductMajorant := by
  unfold logProduct logProductMajorant
  have him : 0 < z.im := etaTailHeight_pos.trans_le hz
  have hsum := (summable_log_one_sub_eta_q him).norm
  exact (norm_tsum_le_tsum_norm hsum).trans
    (hsum.tsum_le_tsum (fun n ↦ norm_log_one_sub_eta_q_le n hz)
      summable_logProductMajorant)

/-- The normalized eta tail is bounded at the infinite cusp. -/
theorem isBoundedAtImInfty_generalizedEtaTail (kappa theta : ℝ) :
    UpperHalfPlane.IsBoundedAtImInfty (generalizedEtaTail kappa theta) := by
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  let C : ℝ :=
    (|exponentA kappa theta| + |exponentB kappa theta| + |exponentA kappa theta|) *
      logProductMajorant
  refine ⟨Real.exp C, etaTailHeight, ?_⟩
  intro z hz
  have hz2 : etaTailHeight ≤ (2 * (z : ℂ)).im := by
    have : etaTailHeight ≤ 2 * z.im := by
      nlinarith [etaTailHeight_nonneg]
    simpa [Complex.mul_im] using this
  have hz4 : etaTailHeight ≤ (4 * (z : ℂ)).im := by
    have : etaTailHeight ≤ 4 * z.im := by
      nlinarith [etaTailHeight_nonneg]
    simpa [Complex.mul_im] using this
  have h1 := norm_logProduct_le hz
  have h2 := norm_logProduct_le hz2
  have h4 := norm_logProduct_le hz4
  unfold generalizedEtaTail generalizedEtaTailOn
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  apply le_trans (Complex.re_le_norm _)
  calc
    ‖(exponentA kappa theta : ℂ) * logProduct (z : ℂ) +
        (exponentB kappa theta : ℂ) * logProduct (2 * (z : ℂ)) +
        (exponentA kappa theta : ℂ) * logProduct (4 * (z : ℂ))‖ ≤
        ‖(exponentA kappa theta : ℂ) * logProduct (z : ℂ)‖ +
          ‖(exponentB kappa theta : ℂ) * logProduct (2 * (z : ℂ))‖ +
          ‖(exponentA kappa theta : ℂ) * logProduct (4 * (z : ℂ))‖ := by
      exact norm_add_le_of_le (norm_add_le _ _) (le_refl _)
    _ = |exponentA kappa theta| * ‖logProduct (z : ℂ)‖ +
          |exponentB kappa theta| * ‖logProduct (2 * (z : ℂ))‖ +
          |exponentA kappa theta| * ‖logProduct (4 * (z : ℂ))‖ := by
      simp only [norm_mul, norm_real, Real.norm_eq_abs]
    _ ≤ |exponentA kappa theta| * logProductMajorant +
          |exponentB kappa theta| * logProductMajorant +
          |exponentA kappa theta| * logProductMajorant := by
      gcongr
    _ = C := by simp only [C]; ring

/-- The q-parameter of every positive affine rescaling tends to zero at the infinite cusp. -/
theorem tendsto_affine_qParam_atImInfty (c : ℝ) (hc : 0 < c) (r : ℝ) :
    Tendsto
      (fun z : UpperHalfPlane ↦
        Function.Periodic.qParam 1 ((c : ℂ) * (z : ℂ) + (r : ℂ)))
      UpperHalfPlane.atImInfty (nhds 0) := by
  have hscale : Tendsto
      (fun z : UpperHalfPlane ↦ (c : ℂ) * (z : ℂ) + (r : ℂ))
      UpperHalfPlane.atImInfty (comap Complex.im atTop) := by
    rw [tendsto_comap_iff]
    simpa [UpperHalfPlane.atImInfty, Function.comp_def, Complex.mul_im] using
      tendsto_comap.const_mul_atTop hc
  exact ((Function.Periodic.qParam_tendsto one_pos).mono_right nhdsWithin_le_nhds).comp hscale

/-- The q-parameter of every positive rescaling tends to zero at the infinite cusp. -/
theorem tendsto_scaled_qParam_atImInfty (c : ℝ) (hc : 0 < c) :
    Tendsto
      (fun z : UpperHalfPlane ↦ Function.Periodic.qParam 1 ((c : ℂ) * (z : ℂ)))
      UpperHalfPlane.atImInfty (nhds 0) := by
  simpa using tendsto_affine_qParam_atImInfty c hc 0

/-- The logarithmic eta-product tail tends to zero after every positive affine rescaling. -/
theorem tendsto_logProduct_affine_atImInfty (c : ℝ) (hc : 0 < c) (r : ℝ) :
    Tendsto
      (fun z : UpperHalfPlane ↦ logProduct ((c : ℂ) * (z : ℂ) + (r : ℂ)))
      UpperHalfPlane.atImInfty (nhds 0) := by
  let f : UpperHalfPlane → ℕ → ℂ := fun z n ↦
    Complex.log (1 - ModularForm.eta_q n
      ((c : ℂ) * (z : ℂ) + (r : ℂ)))
  have hterm (n : ℕ) : Tendsto (fun z : UpperHalfPlane ↦ f z n)
      UpperHalfPlane.atImInfty (nhds 0) := by
    have hq := (tendsto_affine_qParam_atImInfty c hc r).pow (n + 1)
    have hone : Tendsto
        (fun z : UpperHalfPlane ↦
          1 - Function.Periodic.qParam 1
            ((c : ℂ) * (z : ℂ) + (r : ℂ)) ^ (n + 1))
        UpperHalfPlane.atImInfty (nhds 1) := by
      simpa using tendsto_const_nhds.sub hq
    have hlog := hone.clog (by simp : (1 : ℂ) ∈ Complex.slitPlane)
    simpa only [f, ModularForm.eta_q, Complex.log_one] using hlog
  have hbound : ∀ᶠ z in UpperHalfPlane.atImInfty, ∀ n : ℕ,
      ‖f z n‖ ≤ (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by
    filter_upwards [show {z : UpperHalfPlane | etaTailHeight / c ≤ z.im} ∈
        UpperHalfPlane.atImInfty from
      (UpperHalfPlane.atImInfty_mem _).2 ⟨etaTailHeight / c, fun _ hz ↦ hz⟩] with z hz
    intro n
    apply norm_log_one_sub_eta_q_le
    have hscaled : etaTailHeight ≤ c * z.im := by
      have := (div_le_iff₀ hc).mp hz
      simpa [mul_comm] using this
    simpa [Complex.mul_im] using hscaled
  have h := tendsto_tsum_of_dominated_convergence
    summable_logProductMajorant hterm hbound
  simpa only [f, logProduct, tsum_zero] using h

/-- The logarithmic eta-product tail tends to zero after every positive rescaling. -/
theorem tendsto_logProduct_scale_atImInfty (c : ℝ) (hc : 0 < c) :
    Tendsto (fun z : UpperHalfPlane ↦ logProduct ((c : ℂ) * (z : ℂ)))
      UpperHalfPlane.atImInfty (nhds 0) := by
  simpa using tendsto_logProduct_affine_atImInfty c hc 0

/-- The normalized generalized eta tail tends to one at the infinite cusp. -/
theorem tendsto_generalizedEtaTail_atImInfty (kappa theta : ℝ) :
    Tendsto (generalizedEtaTail kappa theta)
      UpperHalfPlane.atImInfty (nhds 1) := by
  have h1 := tendsto_logProduct_scale_atImInfty 1 (by norm_num)
  have h2 := tendsto_logProduct_scale_atImInfty 2 (by norm_num)
  have h4 := tendsto_logProduct_scale_atImInfty 4 (by norm_num)
  have hsum : Tendsto
      (fun z : UpperHalfPlane ↦
        (exponentA kappa theta : ℂ) * logProduct (z : ℂ) +
          (exponentB kappa theta : ℂ) * logProduct (2 * (z : ℂ)) +
          (exponentA kappa theta : ℂ) * logProduct (4 * (z : ℂ)))
      UpperHalfPlane.atImInfty (nhds 0) := by
    simpa using
      ((Filter.Tendsto.const_mul (exponentA kappa theta : ℂ) h1).add
        (Filter.Tendsto.const_mul (exponentB kappa theta : ℂ) h2)).add
          (Filter.Tendsto.const_mul (exponentA kappa theta : ℂ) h4)
  have hexp := hsum.cexp
  change Tendsto
    (fun z : UpperHalfPlane ↦ Complex.exp
      ((exponentA kappa theta : ℂ) * logProduct (z : ℂ) +
        (exponentB kappa theta : ℂ) * logProduct (2 * (z : ℂ)) +
        (exponentA kappa theta : ℂ) * logProduct (4 * (z : ℂ))))
    UpperHalfPlane.atImInfty (nhds 1)
  simpa only [Complex.exp_zero] using hexp

/-- Canonical coefficients of the period-one normalized eta tail. -/
def generalizedEtaCoeff (kappa theta : ℝ) (n : ℕ) : ℂ :=
  (UpperHalfPlane.qExpansion 1 (generalizedEtaTail kappa theta)).coeff n

/-- The normalized eta tail is represented everywhere by its canonical power series. -/
theorem hasSum_generalizedEtaCoeff (kappa theta : ℝ) (z : UpperHalfPlane) :
    HasSum
      (fun n : ℕ ↦ generalizedEtaCoeff kappa theta n •
        Function.Periodic.qParam 1 (z : ℂ) ^ n)
      (generalizedEtaTail kappa theta z) := by
  exact UpperHalfPlane.hasSum_qExpansion one_pos
    (generalizedEtaTail_periodic_comp_ofComplex kappa theta)
    (mdifferentiable_generalizedEtaTail kappa theta)
    (isBoundedAtImInfty_generalizedEtaTail kappa theta) z

/-- Analyticity at the origin of the cusp function used to define the coefficients. -/
theorem analyticAt_cuspFunction_generalizedEtaTail (kappa theta : ℝ) :
    AnalyticAt ℂ
      (UpperHalfPlane.cuspFunction 1 (generalizedEtaTail kappa theta)) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
    (generalizedEtaTail_periodic_comp_ofComplex kappa theta)
    (mdifferentiable_generalizedEtaTail kappa theta)
    (isBoundedAtImInfty_generalizedEtaTail kappa theta)

/-- The generalized eta product has the expected shifted q-expansion. -/
theorem hasSum_generalizedEtaProduct (kappa theta : ℝ) (z : UpperHalfPlane) :
    HasSum
      (fun n : ℕ ↦ generalizedEtaCoeff kappa theta n *
        Complex.exp
          (2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) + theta) * (z : ℂ)))
      (generalizedEtaProduct kappa theta z) := by
  have h := (hasSum_generalizedEtaCoeff kappa theta z).mul_left
    (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * theta * (z : ℂ)))
  rw [generalizedEtaProduct_eq_leading_mul_tail]
  change HasSum _
    (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * theta * (z : ℂ)) *
      generalizedEtaTail kappa theta z)
  refine h.congr_fun ?_
  intro n
  simp only [smul_eq_mul, Function.Periodic.qParam, ofReal_one, div_one]
  rw [← Complex.exp_nat_mul]
  rw [show
      2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) + theta) * (z : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * theta * (z : ℂ) +
          (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ)) by
      push_cast
      ring,
    Complex.exp_add]
  ring

/-- Any everywhere-convergent power-series expansion of the normalized eta tail has the canonical
coefficient sequence.  Together with `hasSum_generalizedEtaProduct`, this is the coefficient
uniqueness statement for the shifted expansion. -/
theorem generalizedEtaCoeff_unique {kappa theta : ℝ} {c : ℕ → ℂ}
    (hc : ∀ z : UpperHalfPlane,
      HasSum
        (fun n : ℕ ↦ c n • Function.Periodic.qParam 1 (z : ℂ) ^ n)
        (generalizedEtaTail kappa theta z))
    (n : ℕ) : c n = generalizedEtaCoeff kappa theta n := by
  let f : BundledEtaTail := ⟨generalizedEtaTail kappa theta⟩
  have hfanalytic : AnalyticAt ℂ
      (UpperHalfPlane.cuspFunction 1 (f : UpperHalfPlane → ℂ)) 0 := by
    simpa only [f, coe_bundledEtaTail] using
      analyticAt_cuspFunction_generalizedEtaTail kappa theta
  have hfseries : ∀ z : UpperHalfPlane,
      HasSum
        (fun m : ℕ ↦ c m • Function.Periodic.qParam 1 (z : ℂ) ^ m)
        (f z) := by
    intro z
    simpa only [f, bundledEtaTail_apply] using hc z
  have hu := UpperHalfPlane.qExpansion_coeff_unique
    (F := BundledEtaTail) (h := (1 : ℝ)) (f := f) one_pos hfanalytic hfseries n
  simpa only [generalizedEtaCoeff, f, coe_bundledEtaTail] using hu

/-- The constant coefficient of the normalized eta tail is one. -/
@[simp]
theorem generalizedEtaCoeff_zero (kappa theta : ℝ) :
    generalizedEtaCoeff kappa theta 0 = 1 := by
  rw [generalizedEtaCoeff, UpperHalfPlane.qExpansion_coeff_zero one_pos
    (analyticAt_cuspFunction_generalizedEtaTail kappa theta)
    (generalizedEtaTail_periodic_comp_ofComplex kappa theta)]
  exact (tendsto_generalizedEtaTail_atImInfty kappa theta).limUnder_eq

end Eta

end

end MeyerProblem
