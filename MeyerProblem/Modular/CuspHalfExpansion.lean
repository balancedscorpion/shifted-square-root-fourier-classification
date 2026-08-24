import MeyerProblem.Eta.QExpansion
import MeyerProblem.Modular.CuspHalf

/-!
# Analytic expansion at the cusp `1 / 2`

This file upgrades the algebraic factorization at `1 / 2` to a genuine analytic cusp expansion.
The normalized factor is period one, holomorphic, tends to one, and is the pullback of a zero-free
analytic function on the open unit disk.  Its canonical Taylor coefficients therefore have
constant term one.  A concrete two-sided bound records the asymptotic needed later by quotient
rigidity.
-/

namespace MeyerProblem

noncomputable section

open Complex Filter Function Set
open scoped Manifold Real

namespace Modular

/-- Complex-plane expression underlying the normalized cusp-half tail. -/
def cuspHalfNormalizedTailOn (kappa theta : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (
    (Eta.exponentA kappa theta : ℂ) * Eta.logProduct z +
      (Eta.exponentB kappa theta : ℂ) * Eta.logProduct (2 * z) +
        (Eta.exponentA kappa theta : ℂ) * Eta.logProduct (z + 1 / 2))

@[simp]
theorem cuspHalfNormalizedTailOn_coe (kappa theta : ℝ) (z : UpperHalfPlane) :
    cuspHalfNormalizedTailOn kappa theta z = cuspHalfNormalizedTail kappa theta z := by
  simp only [cuspHalfNormalizedTailOn, cuspHalfNormalizedTail, cuspHalfTailLog,
    Eta.halfTranslate_coe]

/-- Exact period one of the complex normalized tail. -/
theorem cuspHalfNormalizedTailOn_add_one (kappa theta : ℝ) (z : ℂ) :
    cuspHalfNormalizedTailOn kappa theta (z + 1) =
      cuspHalfNormalizedTailOn kappa theta z := by
  unfold cuspHalfNormalizedTailOn
  congr 1
  have h1 : Eta.logProduct (z + 1) = Eta.logProduct z := by
    simpa using Eta.logProduct_add_nat z 1
  have h2 : Eta.logProduct (2 * (z + 1)) = Eta.logProduct (2 * z) := by
    rw [show 2 * (z + 1) = 2 * z + (2 : ℕ) by push_cast; ring]
    exact Eta.logProduct_add_nat (2 * z) 2
  have hh : Eta.logProduct (z + 1 + 1 / 2) = Eta.logProduct (z + 1 / 2) := by
    rw [show z + 1 + 1 / 2 = (z + 1 / 2) + (1 : ℕ) by push_cast; ring]
    exact Eta.logProduct_add_nat (z + 1 / 2) 1
  rw [h1, h2, hh]

/-- Periodicity in the form used by the cusp-function API. -/
theorem cuspHalfNormalizedTail_periodic_comp_ofComplex (kappa theta : ℝ) :
    Periodic (cuspHalfNormalizedTail kappa theta ∘ UpperHalfPlane.ofComplex) 1 := by
  intro z
  by_cases hz : 0 < z.im
  · have hz' : 0 < (z + 1).im := by simpa using hz
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz,
      UpperHalfPlane.ofComplex_apply_of_im_pos hz']
    rw [← cuspHalfNormalizedTailOn_coe, ← cuspHalfNormalizedTailOn_coe]
    exact cuspHalfNormalizedTailOn_add_one kappa theta z
  · have hzle : z.im ≤ 0 := le_of_not_gt hz
    have hzle' : (z + 1).im ≤ 0 := by simpa using hzle
    rw [Function.comp_apply, Function.comp_apply,
      UpperHalfPlane.ofComplex_apply_eq_of_im_nonpos hzle' hzle]

/-- Holomorphy of the normalized cusp-half tail. -/
theorem mdifferentiable_cuspHalfNormalizedTail (kappa theta : ℝ) :
    MDiff (cuspHalfNormalizedTail kappa theta) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have haffine (c : ℝ) (hc : 0 < c) (r : ℝ) :
      DifferentiableOn ℂ
        (fun z : ℂ ↦ Eta.logProduct ((c : ℂ) * z + (r : ℂ)))
        UpperHalfPlane.upperHalfPlaneSet := by
    exact Eta.differentiableOn_logProduct.comp
      (by fun_prop)
      (by
        intro z hz
        change 0 < (((c : ℂ) * z + (r : ℂ)).im)
        simpa [Complex.mul_im] using mul_pos hc hz)
  have h1 := haffine 1 (by norm_num) 0
  have h2 := haffine 2 (by norm_num) 0
  have hh := haffine 1 (by norm_num) (1 / 2)
  have h1' : DifferentiableOn ℂ Eta.logProduct
      UpperHalfPlane.upperHalfPlaneSet := by
    simpa using h1
  have h2' : DifferentiableOn ℂ (fun z : ℂ ↦ Eta.logProduct (2 * z))
      UpperHalfPlane.upperHalfPlaneSet := by
    simpa using h2
  have hh' : DifferentiableOn ℂ (fun z : ℂ ↦ Eta.logProduct (z + 1 / 2))
      UpperHalfPlane.upperHalfPlaneSet := by
    simpa using hh
  have hA : DifferentiableOn ℂ (fun _ : ℂ ↦ (Eta.exponentA kappa theta : ℂ))
      UpperHalfPlane.upperHalfPlaneSet := differentiableOn_const _
  have hB : DifferentiableOn ℂ (fun _ : ℂ ↦ (Eta.exponentB kappa theta : ℂ))
      UpperHalfPlane.upperHalfPlaneSet := differentiableOn_const _
  have hdiff : DifferentiableOn ℂ (cuspHalfNormalizedTailOn kappa theta)
      UpperHalfPlane.upperHalfPlaneSet := by
    unfold cuspHalfNormalizedTailOn
    exact (((hA.mul h1').add (hB.mul h2')).add (hA.mul hh')).cexp
  refine hdiff.congr ?_
  intro z hz
  simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  exact (cuspHalfNormalizedTailOn_coe kappa theta ⟨z, hz⟩).symm

/-- The normalized factor tends to one at the cusp. -/
theorem tendsto_cuspHalfNormalizedTail_atImInfty (kappa theta : ℝ) :
    Tendsto (cuspHalfNormalizedTail kappa theta)
      UpperHalfPlane.atImInfty (nhds 1) := by
  have h1 := Eta.tendsto_logProduct_affine_atImInfty 1 (by norm_num) 0
  have h2 := Eta.tendsto_logProduct_affine_atImInfty 2 (by norm_num) 0
  have hh := Eta.tendsto_logProduct_affine_atImInfty 1 (by norm_num) (1 / 2)
  have hsum : Tendsto
      (fun z : UpperHalfPlane ↦
        (Eta.exponentA kappa theta : ℂ) * Eta.logProduct (z : ℂ) +
          (Eta.exponentB kappa theta : ℂ) * Eta.logProduct (2 * (z : ℂ)) +
          (Eta.exponentA kappa theta : ℂ) * Eta.logProduct ((z : ℂ) + 1 / 2))
      UpperHalfPlane.atImInfty (nhds 0) := by
    simpa using
      ((Filter.Tendsto.const_mul (Eta.exponentA kappa theta : ℂ) h1).add
        (Filter.Tendsto.const_mul (Eta.exponentB kappa theta : ℂ) h2)).add
          (Filter.Tendsto.const_mul (Eta.exponentA kappa theta : ℂ) hh)
  have hexp := hsum.cexp
  have hexp' : Tendsto (fun z : UpperHalfPlane ↦
      cuspHalfNormalizedTailOn kappa theta (z : ℂ))
      UpperHalfPlane.atImInfty (nhds 1) := by
    simpa only [cuspHalfNormalizedTailOn, Complex.exp_zero] using hexp
  exact hexp'.congr fun z ↦ cuspHalfNormalizedTailOn_coe kappa theta z

theorem isBoundedAtImInfty_cuspHalfNormalizedTail (kappa theta : ℝ) :
    UpperHalfPlane.IsBoundedAtImInfty (cuspHalfNormalizedTail kappa theta) :=
  (tendsto_cuspHalfNormalizedTail_atImInfty kappa theta).isBigO_one ℝ

/-- The zero-free analytic disk factor underlying the normalized cusp expansion. -/
def cuspHalfDiskFactor (kappa theta : ℝ) : ℂ → ℂ :=
  UpperHalfPlane.cuspFunction 1 (cuspHalfNormalizedTail kappa theta)

theorem analyticAt_cuspHalfDiskFactor_zero (kappa theta : ℝ) :
    AnalyticAt ℂ (cuspHalfDiskFactor kappa theta) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
    (cuspHalfNormalizedTail_periodic_comp_ofComplex kappa theta)
    (mdifferentiable_cuspHalfNormalizedTail kappa theta)
    (isBoundedAtImInfty_cuspHalfNormalizedTail kappa theta)

@[simp]
theorem cuspHalfDiskFactor_zero (kappa theta : ℝ) :
    cuspHalfDiskFactor kappa theta 0 = 1 := by
  rw [cuspHalfDiskFactor, UpperHalfPlane.cuspFunction_apply_zero one_pos
    (analyticAt_cuspHalfDiskFactor_zero kappa theta)
    (cuspHalfNormalizedTail_periodic_comp_ofComplex kappa theta)]
  exact (tendsto_cuspHalfNormalizedTail_atImInfty kappa theta).limUnder_eq

/-- The normalized disk factor has no zeros throughout the open unit disk. -/
theorem cuspHalfDiskFactor_ne_zero {kappa theta : ℝ} {q : ℂ} (hq : ‖q‖ < 1) :
    cuspHalfDiskFactor kappa theta q ≠ 0 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  · have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hq0
    let z : UpperHalfPlane := ⟨Function.Periodic.invQParam 1 q, him⟩
    have heq := UpperHalfPlane.eq_cuspFunction z one_ne_zero
      (cuspHalfNormalizedTail_periodic_comp_ofComplex kappa theta)
    rw [Function.Periodic.qParam_right_inv one_ne_zero hq0] at heq
    rw [cuspHalfDiskFactor, heq]
    exact cuspHalfNormalizedTail_ne_zero kappa theta z

/-- Canonical Taylor coefficients of the normalized cusp-half disk factor. -/
def cuspHalfTailCoeff (kappa theta : ℝ) (n : ℕ) : ℂ :=
  (UpperHalfPlane.qExpansion 1 (cuspHalfNormalizedTail kappa theta)).coeff n

theorem hasSum_cuspHalfTailCoeff (kappa theta : ℝ) (z : UpperHalfPlane) :
    HasSum
      (fun n : ℕ ↦ cuspHalfTailCoeff kappa theta n •
        Function.Periodic.qParam 1 (z : ℂ) ^ n)
      (cuspHalfNormalizedTail kappa theta z) :=
  UpperHalfPlane.hasSum_qExpansion one_pos
    (cuspHalfNormalizedTail_periodic_comp_ofComplex kappa theta)
    (mdifferentiable_cuspHalfNormalizedTail kappa theta)
    (isBoundedAtImInfty_cuspHalfNormalizedTail kappa theta) z

@[simp]
theorem cuspHalfTailCoeff_zero (kappa theta : ℝ) :
    cuspHalfTailCoeff kappa theta 0 = 1 := by
  rw [cuspHalfTailCoeff, UpperHalfPlane.qExpansion_coeff_zero one_pos
    (analyticAt_cuspHalfDiskFactor_zero kappa theta)
    (cuspHalfNormalizedTail_periodic_comp_ofComplex kappa theta)]
  exact (tendsto_cuspHalfNormalizedTail_atImInfty kappa theta).limUnder_eq

/-- Concrete uniform upper and lower bounds high in the cusp. -/
theorem exists_cuspHalfNormalizedTail_twoSided (kappa theta : ℝ) :
    ∃ A : ℝ, ∀ z : UpperHalfPlane, A ≤ z.im →
      (1 / 2 : ℝ) < ‖cuspHalfNormalizedTail kappa theta z‖ ∧
        ‖cuspHalfNormalizedTail kappa theta z‖ < 3 / 2 := by
  have hevent : ∀ᶠ z in UpperHalfPlane.atImInfty,
      ‖cuspHalfNormalizedTail kappa theta z - 1‖ < (1 / 2 : ℝ) := by
    have hball := (tendsto_cuspHalfNormalizedTail_atImInfty kappa theta).eventually
      (Metric.ball_mem_nhds (1 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num))
    filter_upwards [hball] with z hz
    simpa only [Metric.mem_ball, dist_eq_norm] using hz
  rcases (UpperHalfPlane.atImInfty_mem
    {z : UpperHalfPlane | ‖cuspHalfNormalizedTail kappa theta z - 1‖ < (1 / 2 : ℝ)}).mp
      hevent with ⟨A, hA⟩
  refine ⟨A, fun z hz ↦ ?_⟩
  have h : ‖cuspHalfNormalizedTail kappa theta z - 1‖ < (1 / 2 : ℝ) :=
    hA z hz
  have hlower := (abs_norm_sub_norm_le (cuspHalfNormalizedTail kappa theta z) 1).trans_lt h
  have hupper := (norm_add_le (cuspHalfNormalizedTail kappa theta z - 1) 1)
  constructor
  · have habs : |‖cuspHalfNormalizedTail kappa theta z‖ - 1| < (1 / 2 : ℝ) := by
      simpa only [norm_one] using hlower
    linarith [abs_lt.mp habs |>.1]
  · calc
      ‖cuspHalfNormalizedTail kappa theta z‖ =
          ‖(cuspHalfNormalizedTail kappa theta z - 1) + 1‖ := by ring_nf
      _ ≤ ‖cuspHalfNormalizedTail kappa theta z - 1‖ + ‖(1 : ℂ)‖ := hupper
      _ < 3 / 2 := by
        rw [norm_one]
        linarith

end Modular

end

end MeyerProblem
