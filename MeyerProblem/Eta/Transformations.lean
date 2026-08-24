import MeyerProblem.Analytic.RightHalfPlanePower
import MeyerProblem.Eta.CanonicalLog
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.NumberTheory.ModularForms.Discriminant

/-!
# Exact transformations of the canonical eta logarithm

Mathlib proves the multiplicative inversion formula for Dedekind's eta function using its
principal complex square root.  This file identifies that square root with the logarithm branch
used by the project and lifts the multiplicative formula to the product-normalized logarithm.
-/

namespace MeyerProblem

noncomputable section

open Complex Function Set
open scoped Real

namespace Eta

/-- Multiplication by `-I` sends the upper half-plane into the open right half-plane. -/
theorem neg_I_mul_mem_rightHalfPlane (z : UpperHalfPlane) :
    -Complex.I * (z : ℂ) ∈ rightHalfPlaneSet := by
  rw [mem_rightHalfPlaneSet_iff]
  simp [Complex.mul_re]
  exact z.im_pos

/-- On the upper half-plane, the right-half-plane logarithm of `-I * z` is the difference of
the principal logarithms of `z` and `I`. -/
theorem LogR_neg_I_mul (z : UpperHalfPlane) :
    LogR (-Complex.I * (z : ℂ)) = Complex.log (z : ℂ) - Complex.log Complex.I := by
  have hz0 : (z : ℂ) ≠ 0 := z.ne_zero
  have harg_pos : 0 < Complex.arg (z : ℂ) := by
    have hnonneg : 0 ≤ Complex.arg (z : ℂ) :=
      Complex.arg_nonneg_iff.mpr z.im_pos.le
    refine lt_of_le_of_ne hnonneg ?_
    intro h
    have := (Complex.arg_eq_zero_iff.mp h.symm).2
    exact z.im_pos.ne' this
  have harg_lt : Complex.arg (z : ℂ) < Real.pi :=
    Complex.arg_lt_pi_iff.mpr (Or.inr z.im_pos.ne')
  have hbranch :
      Complex.arg (z : ℂ) + Complex.arg (-Complex.I) ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_neg_I]
    constructor <;> linarith [Real.pi_pos]
  calc
    LogR (-Complex.I * (z : ℂ)) = Complex.log ((z : ℂ) * -Complex.I) := by
      rw [mul_comm]
      rfl
    _ = Complex.log (z : ℂ) + Complex.log (-Complex.I) :=
      Complex.log_mul hz0 (neg_ne_zero.mpr Complex.I_ne_zero) hbranch
    _ = Complex.log (z : ℂ) - Complex.log Complex.I := by
      rw [Complex.log_neg_I, Complex.log_I]
      ring

/-- The principal square-root factor in mathlib's eta transformation is exactly the exponential
of half the selected right-half-plane logarithm. -/
theorem exp_half_LogR_neg_I_mul (z : UpperHalfPlane) :
    Complex.exp ((1 / 2 : ℂ) * LogR (-Complex.I * (z : ℂ))) =
      (Complex.sqrt Complex.I)⁻¹ * Complex.sqrt (z : ℂ) := by
  rw [LogR_neg_I_mul, sqrt_eq_exp Complex.I_ne_zero,
    sqrt_eq_exp z.ne_zero, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  ring

/-- Mathlib's eta inversion law rewritten with the project's selected right-half-plane branch. -/
theorem eta_S (z : UpperHalfPlane) :
    ModularForm.eta (-1 / (z : ℂ)) =
      Complex.exp ((1 / 2 : ℂ) * LogR (-Complex.I * (z : ℂ))) *
        ModularForm.eta (z : ℂ) := by
  have heta :
      ModularForm.eta (-1 / (z : ℂ)) =
        (Complex.sqrt Complex.I)⁻¹ *
          (Complex.sqrt (z : ℂ) * ModularForm.eta (z : ℂ)) := by
    simpa only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply] using
      ModularForm.eta_comp_eq_csqrt_I_inv z.2
  rw [exp_half_LogR_neg_I_mul]
  simpa only [mul_assoc] using heta

/-- The exact inversion law for the product-normalized eta logarithm from the paper's section
*Real powers of eta and exact automorphy*.  The right-hand logarithm is the branch on the right
half-plane, so this equality has no hidden integral multiple of `2 * pi * I`. -/
theorem canonicalLog_S (z : UpperHalfPlane) :
    canonicalLog (-1 / (z : ℂ)) =
      canonicalLog (z : ℂ) + (1 / 2 : ℂ) * LogR (-Complex.I * (z : ℂ)) := by
  let f : ℂ → ℂ := fun w ↦ canonicalLog (-1 / w)
  let g : ℂ → ℂ := fun w ↦
    canonicalLog w + (1 / 2 : ℂ) * LogR (-Complex.I * w)
  let U : Set ℂ := UpperHalfPlane.upperHalfPlaneSet
  have hS_mem : ∀ w ∈ U, -1 / w ∈ U := by
    intro w hw
    let u : UpperHalfPlane := ⟨w, hw⟩
    change 0 < (-1 / w).im
    simpa only [Nat.cast_one] using UpperHalfPlane.im_pnat_div_pos 1 u
  have hf : DifferentiableOn ℂ f U := by
    intro w hw
    have houter : DifferentiableAt ℂ canonicalLog (-1 / w) :=
      (differentiableOn_canonicalLog (-1 / w) (hS_mem w hw)).differentiableAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (hS_mem w hw))
    have hinner : DifferentiableAt ℂ (fun y : ℂ ↦ -1 / y) w := by
      fun_prop (disch := exact (⟨w, hw⟩ : UpperHalfPlane).ne_zero)
    exact (houter.comp w hinner).differentiableWithinAt
  have hlogR : DifferentiableOn ℂ (fun w : ℂ ↦ LogR (-Complex.I * w)) U := by
    intro w hw
    have hmem : -Complex.I * w ∈ rightHalfPlaneSet :=
      neg_I_mul_mem_rightHalfPlane ⟨w, hw⟩
    have houter : DifferentiableAt ℂ LogR (-Complex.I * w) :=
      Complex.differentiableAt_log (rightHalfPlaneSet_subset_slitPlane hmem)
    have hinner : DifferentiableAt ℂ (fun y : ℂ ↦ -Complex.I * y) w := by
      fun_prop
    exact (houter.comp w hinner).differentiableWithinAt
  have hg : DifferentiableOn ℂ g U := by
    exact differentiableOn_canonicalLog.add
      ((differentiableOn_const (c := (1 / 2 : ℂ))).mul hlogR)
  have hexp : U.EqOn (fun w ↦ Complex.exp (f w)) (fun w ↦ Complex.exp (g w)) := by
    intro w hw
    let u : UpperHalfPlane := ⟨w, hw⟩
    calc
      Complex.exp (f w) = ModularForm.eta (-1 / w) := by
        exact exp_canonicalLog (hS_mem w hw)
      _ = Complex.exp ((1 / 2 : ℂ) * LogR (-Complex.I * w)) *
          ModularForm.eta w := eta_S u
      _ = Complex.exp (g w) := by
        rw [show g w = canonicalLog w +
            (1 / 2 : ℂ) * LogR (-Complex.I * w) by rfl,
          Complex.exp_add, exp_canonicalLog hw]
        ring
  have hderiv : U.EqOn (deriv f) (deriv g) := by
    intro w hw
    have hfa : DifferentiableAt ℂ f w :=
      (hf w hw).differentiableAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hw)
    have hga : DifferentiableAt ℂ g w :=
      (hg w hw).differentiableAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hw)
    have hevent :
        (fun y ↦ Complex.exp (f y)) =ᶠ[nhds w] (fun y ↦ Complex.exp (g y)) := by
      filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hw] with y hy
      exact hexp hy
    have hd := hevent.deriv_eq
    rw [(hfa.hasDerivAt.cexp).deriv, (hga.hasDerivAt.cexp).deriv] at hd
    have hpoint : Complex.exp (f w) = Complex.exp (g w) := hexp hw
    rw [← hpoint] at hd
    exact mul_left_cancel₀ (Complex.exp_ne_zero (f w)) hd
  have hI : Complex.I ∈ U := by simp [U]
  have hbase : f Complex.I = g Complex.I := by
    simp [f, g, LogR]
  have hfg : U.EqOn f g :=
    UpperHalfPlane.isOpen_upperHalfPlaneSet.eqOn_of_deriv_eq
      (Convex.isPreconnected (convex_halfSpace_im_gt 0)) hf hg hderiv hI hbase
  exact hfg z.2

/-- Upper-half-plane form of the exact inversion law. -/
theorem logEta_S (z : UpperHalfPlane) :
    canonicalLog (-1 / (z : ℂ)) =
      logEta z + (1 / 2 : ℂ) * LogR (-Complex.I * (z : ℂ)) := by
  simpa only [logEta_apply] using canonicalLog_S z

end Eta

end

end MeyerProblem
