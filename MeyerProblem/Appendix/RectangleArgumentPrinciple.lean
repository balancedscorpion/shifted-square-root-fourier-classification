import MeyerProblem.Appendix.GreenStokesBridge
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Rectangle argument principle primitives

This module proves the winding-number calculation needed by the theta-domain contour directly
from Mathlib's rectangle Cauchy theorem and elementary one-variable integrals.  In particular it
does not assume a residue or argument-principle theorem.
-/

namespace MeyerProblem.Appendix

noncomputable section

open Complex MeasureTheory Set
open scoped Interval

/-- Positively oriented integral around an axis-parallel rectangle. -/
def rectangleBoundaryIntegral (G : ℂ → ℂ) (x₀ x₁ y₀ y₁ : ℝ) : ℂ :=
  (∫ x : ℝ in x₀..x₁, G (x + y₀ * I)) -
    (∫ x : ℝ in x₀..x₁, G (x + y₁ * I)) +
    I * (∫ y : ℝ in y₀..y₁, G (x₁ + y * I)) -
    I * (∫ y : ℝ in y₀..y₁, G (x₀ + y * I))

/-- Cauchy--Goursat in the rectangle-boundary notation. -/
theorem rectangleBoundaryIntegral_eq_zero_of_differentiableOn
    (G : ℂ → ℂ) (x₀ x₁ y₀ y₁ : ℝ)
    (hG : DifferentiableOn ℂ G
      ([[x₀, x₁]] ×ℂ [[y₀, y₁]])) :
    rectangleBoundaryIntegral G x₀ x₁ y₀ y₁ = 0 := by
  simpa [rectangleBoundaryIntegral, smul_eq_mul] using
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      G (x₀ + y₀ * I) (x₁ + y₁ * I) (by simpa using hG)

/-- Splitting a rectangle at a vertical line adds its two boundary integrals; the artificial
internal sides cancel. -/
theorem rectangleBoundaryIntegral_split_vertical
    (G : ℂ → ℂ) (x₀ x₁ x₂ y₀ y₁ : ℝ)
    (hb₀ : IntervalIntegrable (fun x : ℝ ↦ G (x + y₀ * I)) volume x₀ x₁)
    (hb₁ : IntervalIntegrable (fun x : ℝ ↦ G (x + y₀ * I)) volume x₁ x₂)
    (ht₀ : IntervalIntegrable (fun x : ℝ ↦ G (x + y₁ * I)) volume x₀ x₁)
    (ht₁ : IntervalIntegrable (fun x : ℝ ↦ G (x + y₁ * I)) volume x₁ x₂) :
    rectangleBoundaryIntegral G x₀ x₂ y₀ y₁ =
      rectangleBoundaryIntegral G x₀ x₁ y₀ y₁ +
        rectangleBoundaryIntegral G x₁ x₂ y₀ y₁ := by
  unfold rectangleBoundaryIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals hb₀ hb₁,
    ← intervalIntegral.integral_add_adjacent_intervals ht₀ ht₁]
  ring

/-- Splitting a rectangle at a horizontal line adds its two boundary integrals. -/
theorem rectangleBoundaryIntegral_split_horizontal
    (G : ℂ → ℂ) (x₀ x₁ y₀ y₁ y₂ : ℝ)
    (hl₀ : IntervalIntegrable (fun y : ℝ ↦ G (x₀ + y * I)) volume y₀ y₁)
    (hl₁ : IntervalIntegrable (fun y : ℝ ↦ G (x₀ + y * I)) volume y₁ y₂)
    (hr₀ : IntervalIntegrable (fun y : ℝ ↦ G (x₁ + y * I)) volume y₀ y₁)
    (hr₁ : IntervalIntegrable (fun y : ℝ ↦ G (x₁ + y * I)) volume y₁ y₂) :
    rectangleBoundaryIntegral G x₀ x₁ y₀ y₂ =
      rectangleBoundaryIntegral G x₀ x₁ y₀ y₁ +
        rectangleBoundaryIntegral G x₀ x₁ y₁ y₂ := by
  unfold rectangleBoundaryIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals hl₀ hl₁,
    ← intervalIntegral.integral_add_adjacent_intervals hr₀ hr₁]
  ring

/-- Three-column form of rectangle additivity. -/
theorem rectangleBoundaryIntegral_split_three_vertical
    (G : ℂ → ℂ) (x₀ x₁ x₂ x₃ y₀ y₁ : ℝ)
    (hb₀ : IntervalIntegrable (fun x : ℝ ↦ G (x + y₀ * I)) volume x₀ x₁)
    (hb₁ : IntervalIntegrable (fun x : ℝ ↦ G (x + y₀ * I)) volume x₁ x₂)
    (hb₂ : IntervalIntegrable (fun x : ℝ ↦ G (x + y₀ * I)) volume x₂ x₃)
    (ht₀ : IntervalIntegrable (fun x : ℝ ↦ G (x + y₁ * I)) volume x₀ x₁)
    (ht₁ : IntervalIntegrable (fun x : ℝ ↦ G (x + y₁ * I)) volume x₁ x₂)
    (ht₂ : IntervalIntegrable (fun x : ℝ ↦ G (x + y₁ * I)) volume x₂ x₃) :
    rectangleBoundaryIntegral G x₀ x₃ y₀ y₁ =
      rectangleBoundaryIntegral G x₀ x₁ y₀ y₁ +
        rectangleBoundaryIntegral G x₁ x₂ y₀ y₁ +
          rectangleBoundaryIntegral G x₂ x₃ y₀ y₁ := by
  rw [rectangleBoundaryIntegral_split_vertical G x₀ x₁ x₃ y₀ y₁
    hb₀ (hb₁.trans hb₂) ht₀ (ht₁.trans ht₂)]
  rw [rectangleBoundaryIntegral_split_vertical G x₁ x₂ x₃ y₀ y₁
    hb₁ hb₂ ht₁ ht₂]
  ring

/-- Three-row form of rectangle additivity. -/
theorem rectangleBoundaryIntegral_split_three_horizontal
    (G : ℂ → ℂ) (x₀ x₁ y₀ y₁ y₂ y₃ : ℝ)
    (hl₀ : IntervalIntegrable (fun y : ℝ ↦ G (x₀ + y * I)) volume y₀ y₁)
    (hl₁ : IntervalIntegrable (fun y : ℝ ↦ G (x₀ + y * I)) volume y₁ y₂)
    (hl₂ : IntervalIntegrable (fun y : ℝ ↦ G (x₀ + y * I)) volume y₂ y₃)
    (hr₀ : IntervalIntegrable (fun y : ℝ ↦ G (x₁ + y * I)) volume y₀ y₁)
    (hr₁ : IntervalIntegrable (fun y : ℝ ↦ G (x₁ + y * I)) volume y₁ y₂)
    (hr₂ : IntervalIntegrable (fun y : ℝ ↦ G (x₁ + y * I)) volume y₂ y₃) :
    rectangleBoundaryIntegral G x₀ x₁ y₀ y₃ =
      rectangleBoundaryIntegral G x₀ x₁ y₀ y₁ +
        rectangleBoundaryIntegral G x₀ x₁ y₁ y₂ +
          rectangleBoundaryIntegral G x₀ x₁ y₂ y₃ := by
  rw [rectangleBoundaryIntegral_split_horizontal G x₀ x₁ y₀ y₁ y₃
    hl₀ (hl₁.trans hl₂) hr₀ (hr₁.trans hr₂)]
  rw [rectangleBoundaryIntegral_split_horizontal G x₀ x₁ y₁ y₂ y₃
    hl₁ hl₂ hr₁ hr₂]
  ring

private theorem inv_sub_I_mul (x r : ℝ) (hr : r ≠ 0) :
    ((x : ℂ) - (r : ℂ) * I)⁻¹ =
      ((x / (x ^ 2 + r ^ 2) : ℝ) : ℂ) +
        I * ((r / (x ^ 2 + r ^ 2) : ℝ) : ℂ) := by
  have ha : (x : ℂ) - (r : ℂ) * I ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp [hr] at him
  have hden : x ^ 2 + r ^ 2 ≠ 0 := by positivity
  apply (mul_eq_one_iff_inv_eq₀ ha).mp
  push_cast
  field_simp [hden]
  rw [show ((x : ℂ) - (r : ℂ) * I) * ((x : ℂ) + (r : ℂ) * I) =
      ((x ^ 2 + r ^ 2 : ℝ) : ℂ) by
    apply Complex.ext <;> norm_cast <;> simp [Complex.mul_re, Complex.mul_im] <;> ring]
  convert div_self (show ((x ^ 2 + r ^ 2 : ℝ) : ℂ) ≠ 0 by exact_mod_cast hden) using 1
  norm_num

private theorem inv_add_I_mul (x r : ℝ) (hr : r ≠ 0) :
    ((x : ℂ) + (r : ℂ) * I)⁻¹ =
      ((x / (x ^ 2 + r ^ 2) : ℝ) : ℂ) -
        I * ((r / (x ^ 2 + r ^ 2) : ℝ) : ℂ) := by
  rw [show (x : ℂ) + (r : ℂ) * I = (x : ℂ) - ((-r : ℝ) : ℂ) * I by
      push_cast
      ring,
    inv_sub_I_mul x (-r) (neg_ne_zero.mpr hr)]
  simp only [neg_sq, neg_div]
  push_cast
  ring

private theorem intervalIntegral_odd_div_sq_add_sq (r : ℝ) :
    (∫ x : ℝ in -r..r, x / (x ^ 2 + r ^ 2)) = 0 := by
  by_cases hr : r = 0
  · simp [hr]
  let g : ℝ → ℝ := fun x ↦ x / (x ^ 2 + r ^ 2)
  have hgcont : Continuous g := by
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro x hzero
    have : 0 < x ^ 2 + r ^ 2 := by positivity
    linarith
  have hsub := intervalIntegral.integral_comp_neg (f := g) (a := -r) (b := r)
  have hleft : (∫ x : ℝ in -r..r, g (-x)) = -(∫ x : ℝ in -r..r, g x) := by
    calc
      (∫ x : ℝ in -r..r, g (-x)) = ∫ x : ℝ in -r..r, -g x := by
        apply intervalIntegral.integral_congr
        intro x _
        dsimp [g]
        ring
      _ = -(∫ x : ℝ in -r..r, g x) := intervalIntegral.integral_neg
  rw [hleft] at hsub
  simp only [neg_neg] at hsub
  have : (∫ x : ℝ in -r..r, g x) = 0 := by linarith
  exact this

private theorem intervalIntegral_r_div_sq_add_sq (r : ℝ) (hr : 0 < r) :
    (∫ x : ℝ in -r..r, r / (x ^ 2 + r ^ 2)) = Real.pi / 2 := by
  rw [intervalIntegral.integral_congr (fun x _ ↦ by
    rw [add_comm (x ^ 2)])]
  rw [integral_div_sq_add_sq]
  have hr0 : r ≠ 0 := hr.ne'
  rw [div_self hr0, neg_div, div_self hr0, Real.arctan_one, Real.arctan_neg]
  rw [Real.arctan_one]
  ring

private theorem bottom_square_inverse_integral (r : ℝ) (hr : 0 < r) :
    (∫ x : ℝ in -r..r, (((x : ℂ) - (r : ℂ) * I)⁻¹)) =
      I * (Real.pi / 2 : ℝ) := by
  have hden : ∀ x : ℝ, x ^ 2 + r ^ 2 ≠ 0 := fun x ↦ by positivity
  have hreal : Continuous (fun x : ℝ ↦ x / (x ^ 2 + r ^ 2)) :=
    continuous_id.div₀ (by fun_prop) hden
  have himag : Continuous (fun x : ℝ ↦ r / (x ^ 2 + r ^ 2)) :=
    continuous_const.div₀ (by fun_prop) hden
  rw [intervalIntegral.integral_congr (fun x _ ↦ inv_sub_I_mul x r hr.ne')]
  rw [intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_ofReal,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal,
      intervalIntegral_odd_div_sq_add_sq,
      intervalIntegral_r_div_sq_add_sq r hr]
    simp
  · exact (Complex.continuous_ofReal.comp hreal).intervalIntegrable
      (μ := volume) _ _
  · exact (continuous_const.mul
      (Complex.continuous_ofReal.comp himag)).intervalIntegrable
        (μ := volume) _ _

private theorem top_square_inverse_integral (r : ℝ) (hr : 0 < r) :
    (∫ x : ℝ in -r..r, (((x : ℂ) + (r : ℂ) * I)⁻¹)) =
      -I * (Real.pi / 2 : ℝ) := by
  have hden : ∀ x : ℝ, x ^ 2 + r ^ 2 ≠ 0 := fun x ↦ by positivity
  have hreal : Continuous (fun x : ℝ ↦ x / (x ^ 2 + r ^ 2)) :=
    continuous_id.div₀ (by fun_prop) hden
  have himag : Continuous (fun x : ℝ ↦ r / (x ^ 2 + r ^ 2)) :=
    continuous_const.div₀ (by fun_prop) hden
  rw [intervalIntegral.integral_congr (fun x _ ↦ inv_add_I_mul x r hr.ne')]
  rw [intervalIntegral.integral_sub]
  · rw [intervalIntegral.integral_ofReal,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal,
      intervalIntegral_odd_div_sq_add_sq,
      intervalIntegral_r_div_sq_add_sq r hr]
    simp
  · exact (Complex.continuous_ofReal.comp hreal).intervalIntegrable
      (μ := volume) _ _
  · exact (continuous_const.mul
      (Complex.continuous_ofReal.comp himag)).intervalIntegrable
        (μ := volume) _ _

private theorem inv_real_add_I (r y : ℝ) (hr : r ≠ 0) :
    (((r : ℂ) + (y : ℂ) * I)⁻¹) =
      ((r / (r ^ 2 + y ^ 2) : ℝ) : ℂ) -
        I * ((y / (r ^ 2 + y ^ 2) : ℝ) : ℂ) := by
  have ha : (r : ℂ) + (y : ℂ) * I ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [hr] at hre
  have hden : r ^ 2 + y ^ 2 ≠ 0 := by positivity
  apply (mul_eq_one_iff_inv_eq₀ ha).mp
  push_cast
  field_simp [hden]
  rw [show ((r : ℂ) + (y : ℂ) * I) * ((r : ℂ) - (y : ℂ) * I) =
      ((r ^ 2 + y ^ 2 : ℝ) : ℂ) by
    apply Complex.ext <;> norm_cast <;> simp [Complex.mul_re, Complex.mul_im] <;> ring]
  convert div_self (show ((r ^ 2 + y ^ 2 : ℝ) : ℂ) ≠ 0 by exact_mod_cast hden) using 1
  norm_num

private theorem inv_neg_real_add_I (r y : ℝ) (hr : r ≠ 0) :
    (((-r : ℝ) : ℂ) + (y : ℂ) * I)⁻¹ =
      -((r / (r ^ 2 + y ^ 2) : ℝ) : ℂ) -
        I * ((y / (r ^ 2 + y ^ 2) : ℝ) : ℂ) := by
  have h := inv_real_add_I (-r) y (neg_ne_zero.mpr hr)
  simpa only [neg_sq, neg_div, ofReal_neg] using h

/-- The inverse function has integral `2*pi*i` around a centered square. -/
theorem rectangleBoundaryIntegral_inv_centered_square
    (r : ℝ) (hr : 0 < r) :
    rectangleBoundaryIntegral (fun z : ℂ ↦ z⁻¹) (-r) r (-r) r =
      2 * Real.pi * I := by
  rw [rectangleBoundaryIntegral]
  simp only [ofReal_neg]
  simp only [neg_mul]
  change
    ((∫ x : ℝ in -r..r, (((x : ℂ) - (r : ℂ) * I)⁻¹)) -
      (∫ x : ℝ in -r..r, (((x : ℂ) + (r : ℂ) * I)⁻¹)) +
      I * (∫ y : ℝ in -r..r, (((r : ℂ) + (y : ℂ) * I)⁻¹)) -
      I * (∫ y : ℝ in -r..r, (((-r : ℂ) + (y : ℂ) * I)⁻¹)) = _)
  rw [bottom_square_inverse_integral r hr,
    top_square_inverse_integral r hr]
  have hright :
      (∫ y : ℝ in -r..r, (((r : ℂ) + (y : ℂ) * I)⁻¹)) =
        Real.pi / 2 - I * 0 := by
    have hden : ∀ y : ℝ, r ^ 2 + y ^ 2 ≠ 0 := fun y ↦ by positivity
    have hreal : Continuous (fun y : ℝ ↦ r / (r ^ 2 + y ^ 2)) :=
      continuous_const.div₀ (by fun_prop) hden
    have himag : Continuous (fun y : ℝ ↦ y / (r ^ 2 + y ^ 2)) :=
      continuous_id.div₀ (by fun_prop) hden
    have hR : (∫ y : ℝ in -r..r, r / (r ^ 2 + y ^ 2)) = Real.pi / 2 := by
      simpa only [add_comm (r ^ 2)] using intervalIntegral_r_div_sq_add_sq r hr
    have hO : (∫ y : ℝ in -r..r, y / (r ^ 2 + y ^ 2)) = 0 := by
      simpa only [add_comm (r ^ 2)] using intervalIntegral_odd_div_sq_add_sq r
    rw [intervalIntegral.integral_congr (fun y _ ↦ inv_real_add_I r y hr.ne')]
    · rw [intervalIntegral.integral_sub]
      · rw [intervalIntegral.integral_ofReal,
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_ofReal, hR, hO]
        simp
      · exact (Complex.continuous_ofReal.comp hreal).intervalIntegrable
          (μ := volume) _ _
      · exact (continuous_const.mul
          (Complex.continuous_ofReal.comp himag)).intervalIntegrable
            (μ := volume) _ _
  have hleft :
      (∫ y : ℝ in -r..r, (((-r : ℝ) : ℂ) + (y : ℂ) * I)⁻¹) =
        -(Real.pi / 2 : ℝ) - I * 0 := by
    have hden : ∀ y : ℝ, r ^ 2 + y ^ 2 ≠ 0 := fun y ↦ by positivity
    have hreal : Continuous (fun y : ℝ ↦ r / (r ^ 2 + y ^ 2)) :=
      continuous_const.div₀ (by fun_prop) hden
    have himag : Continuous (fun y : ℝ ↦ y / (r ^ 2 + y ^ 2)) :=
      continuous_id.div₀ (by fun_prop) hden
    have hR : (∫ y : ℝ in -r..r, r / (r ^ 2 + y ^ 2)) = Real.pi / 2 := by
      simpa only [add_comm (r ^ 2)] using intervalIntegral_r_div_sq_add_sq r hr
    have hO : (∫ y : ℝ in -r..r, y / (r ^ 2 + y ^ 2)) = 0 := by
      simpa only [add_comm (r ^ 2)] using intervalIntegral_odd_div_sq_add_sq r
    rw [intervalIntegral.integral_congr (fun y _ ↦ inv_neg_real_add_I r y hr.ne')]
    · rw [intervalIntegral.integral_sub]
      · rw [intervalIntegral.integral_neg,
          intervalIntegral.integral_ofReal,
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_ofReal, hR, hO]
        simp
      · exact (Complex.continuous_ofReal.comp hreal).neg.intervalIntegrable
          (μ := volume) _ _
      · exact (continuous_const.mul
          (Complex.continuous_ofReal.comp himag)).intervalIntegrable
            (μ := volume) _ _
  rw [hright]
  rw [show (fun y : ℝ ↦ ((-r : ℂ) + (y : ℂ) * I)⁻¹) =
      (fun y : ℝ ↦ (((-r : ℝ) : ℂ) + (y : ℂ) * I)⁻¹) by
        funext y
        push_cast
        rfl,
    hleft]
  push_cast
  ring

/-- Translation invariance of the centered-square inverse integral. -/
theorem rectangleBoundaryIntegral_inv_sub_center_square
    (c : ℂ) (r : ℝ) (hr : 0 < r) :
    rectangleBoundaryIntegral (fun z : ℂ ↦ (z - c)⁻¹)
        (c.re - r) (c.re + r) (c.im - r) (c.im + r) =
      2 * Real.pi * I := by
  have hbottom : (fun x : ℝ ↦
      (((x : ℂ) + ((c.im - r : ℝ) : ℂ) * I - c)⁻¹)) =
      (fun x : ℝ ↦ (((x - c.re : ℝ) : ℂ) - (r : ℂ) * I)⁻¹) := by
    funext x
    congr 1
    apply Complex.ext <;> simp
  have htop : (fun x : ℝ ↦
      (((x : ℂ) + ((c.im + r : ℝ) : ℂ) * I - c)⁻¹)) =
      (fun x : ℝ ↦ (((x - c.re : ℝ) : ℂ) + (r : ℂ) * I)⁻¹) := by
    funext x
    congr 1
    apply Complex.ext <;> simp
  have hright : (fun y : ℝ ↦
      ((((c.re + r : ℝ) : ℂ) + (y : ℂ) * I - c)⁻¹)) =
      (fun y : ℝ ↦ ((r : ℂ) + ((y - c.im : ℝ) : ℂ) * I)⁻¹) := by
    funext y
    congr 1
    apply Complex.ext <;> simp
  have hleft : (fun y : ℝ ↦
      ((((c.re - r : ℝ) : ℂ) + (y : ℂ) * I - c)⁻¹)) =
      (fun y : ℝ ↦ (((-r : ℂ) + ((y - c.im : ℝ) : ℂ) * I)⁻¹)) := by
    funext y
    congr 1
    apply Complex.ext <;> simp
  unfold rectangleBoundaryIntegral
  rw [hbottom, htop, hright, hleft]
  have hb :
      (∫ x : ℝ in c.re - r..c.re + r,
        (((x - c.re : ℝ) : ℂ) - (r : ℂ) * I)⁻¹) =
        ∫ x : ℝ in -r..r, (((x : ℂ) - (r : ℂ) * I)⁻¹) := by
    simpa only [sub_sub_cancel_left, add_sub_cancel_left] using
      (intervalIntegral.integral_comp_sub_right
        (f := fun x : ℝ ↦ (((x : ℂ) - (r : ℂ) * I)⁻¹))
        (a := c.re - r) (b := c.re + r) c.re)
  have ht :
      (∫ x : ℝ in c.re - r..c.re + r,
        (((x - c.re : ℝ) : ℂ) + (r : ℂ) * I)⁻¹) =
        ∫ x : ℝ in -r..r, (((x : ℂ) + (r : ℂ) * I)⁻¹) := by
    simpa only [sub_sub_cancel_left, add_sub_cancel_left] using
      (intervalIntegral.integral_comp_sub_right
        (f := fun x : ℝ ↦ (((x : ℂ) + (r : ℂ) * I)⁻¹))
        (a := c.re - r) (b := c.re + r) c.re)
  have hrgt :
      (∫ y : ℝ in c.im - r..c.im + r,
        ((r : ℂ) + ((y - c.im : ℝ) : ℂ) * I)⁻¹) =
        ∫ y : ℝ in -r..r, ((r : ℂ) + (y : ℂ) * I)⁻¹ := by
    simpa only [sub_sub_cancel_left, add_sub_cancel_left] using
      (intervalIntegral.integral_comp_sub_right
        (f := fun y : ℝ ↦ (((r : ℂ) + (y : ℂ) * I)⁻¹))
        (a := c.im - r) (b := c.im + r) c.im)
  have hlft :
      (∫ y : ℝ in c.im - r..c.im + r,
        ((-r : ℂ) + ((y - c.im : ℝ) : ℂ) * I)⁻¹) =
        ∫ y : ℝ in -r..r, ((-r : ℂ) + (y : ℂ) * I)⁻¹ := by
    simpa only [sub_sub_cancel_left, add_sub_cancel_left] using
      (intervalIntegral.integral_comp_sub_right
        (f := fun y : ℝ ↦ (((-r : ℂ) + (y : ℂ) * I)⁻¹))
        (a := c.im - r) (b := c.im + r) c.im)
  rw [hb, ht, hrgt, hlft]
  convert rectangleBoundaryIntegral_inv_centered_square r hr using 1
  all_goals simp [rectangleBoundaryIntegral, sub_eq_add_neg]

private theorem intervalIntegrable_inv_sub_horizontal
    (c : ℂ) {y : ℝ} (hy : y ≠ c.im) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ (((x : ℂ) + (y : ℂ) * I - c)⁻¹))
      volume a b := by
  apply Continuous.intervalIntegrable
  apply Continuous.inv₀ (by fun_prop)
  intro x hzero
  have him : y - c.im = 0 := by
    simpa using congrArg Complex.im hzero
  have him' : y = c.im := sub_eq_zero.mp him
  exact hy him'

private theorem intervalIntegrable_inv_sub_vertical
    (c : ℂ) {x : ℝ} (hx : x ≠ c.re) (a b : ℝ) :
    IntervalIntegrable (fun y : ℝ ↦ (((x : ℂ) + (y : ℂ) * I - c)⁻¹))
      volume a b := by
  apply Continuous.intervalIntegrable
  apply Continuous.inv₀ (by fun_prop)
  intro y hzero
  have hre : x - c.re = 0 := by
    simpa using congrArg Complex.re hzero
  have hre' : x = c.re := sub_eq_zero.mp hre
  exact hx hre'

theorem rectangleBoundaryIntegral_inv_sub_eq_zero_of_right_lt_re
    (c : ℂ) {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hxc : x₁ < c.re) :
    rectangleBoundaryIntegral (fun z : ℂ ↦ (z - c)⁻¹) x₀ x₁ y₀ y₁ = 0 := by
  apply rectangleBoundaryIntegral_eq_zero_of_differentiableOn
  intro z hz
  rw [uIcc_of_le hx] at hz
  have hzne : z - c ≠ 0 := by
    intro hzero
    have hzc : z = c := sub_eq_zero.mp hzero
    subst z
    linarith [hz.1.2]
  have hdiff : DifferentiableAt ℂ (fun w : ℂ ↦ w - c) z := by fun_prop
  exact (hdiff.inv hzne).differentiableWithinAt

theorem rectangleBoundaryIntegral_inv_sub_eq_zero_of_re_lt_left
    (c : ℂ) {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hcx : c.re < x₀) :
    rectangleBoundaryIntegral (fun z : ℂ ↦ (z - c)⁻¹) x₀ x₁ y₀ y₁ = 0 := by
  apply rectangleBoundaryIntegral_eq_zero_of_differentiableOn
  intro z hz
  rw [uIcc_of_le hx] at hz
  have hzne : z - c ≠ 0 := by
    intro hzero
    have hzc : z = c := sub_eq_zero.mp hzero
    subst z
    linarith [hz.1.1]
  have hdiff : DifferentiableAt ℂ (fun w : ℂ ↦ w - c) z := by fun_prop
  exact (hdiff.inv hzne).differentiableWithinAt

theorem rectangleBoundaryIntegral_inv_sub_eq_zero_of_top_lt_im
    (c : ℂ) {x₀ x₁ y₀ y₁ : ℝ} (hy : y₀ ≤ y₁) (hyc : y₁ < c.im) :
    rectangleBoundaryIntegral (fun z : ℂ ↦ (z - c)⁻¹) x₀ x₁ y₀ y₁ = 0 := by
  apply rectangleBoundaryIntegral_eq_zero_of_differentiableOn
  intro z hz
  rw [uIcc_of_le hy] at hz
  have hzne : z - c ≠ 0 := by
    intro hzero
    have hzc : z = c := sub_eq_zero.mp hzero
    subst z
    linarith [hz.2.2]
  have hdiff : DifferentiableAt ℂ (fun w : ℂ ↦ w - c) z := by fun_prop
  exact (hdiff.inv hzne).differentiableWithinAt

theorem rectangleBoundaryIntegral_inv_sub_eq_zero_of_im_lt_bottom
    (c : ℂ) {x₀ x₁ y₀ y₁ : ℝ} (hy : y₀ ≤ y₁) (hcy : c.im < y₀) :
    rectangleBoundaryIntegral (fun z : ℂ ↦ (z - c)⁻¹) x₀ x₁ y₀ y₁ = 0 := by
  apply rectangleBoundaryIntegral_eq_zero_of_differentiableOn
  intro z hz
  rw [uIcc_of_le hy] at hz
  have hzne : z - c ≠ 0 := by
    intro hzero
    have hzc : z = c := sub_eq_zero.mp hzero
    subst z
    linarith [hz.2.1]
  have hdiff : DifferentiableAt ℂ (fun w : ℂ ↦ w - c) z := by fun_prop
  exact (hdiff.inv hzne).differentiableWithinAt

/-- The inverse kernel integrates to `2*pi*i` on any positively oriented rectangle containing its
center strictly in the interior.  The proof is a nine-rectangle subdivision down to the explicit
centered-square computation above. -/
theorem rectangleBoundaryIntegral_inv_sub_of_mem_interior
    (c : ℂ) {x₀ x₁ y₀ y₁ r : ℝ} (hr : 0 < r)
    (hx₀ : x₀ ≤ c.re - r) (hx₁ : c.re + r ≤ x₁)
    (hy₀ : y₀ ≤ c.im - r) (hy₁ : c.im + r ≤ y₁) :
    rectangleBoundaryIntegral (fun z : ℂ ↦ (z - c)⁻¹) x₀ x₁ y₀ y₁ =
      2 * Real.pi * I := by
  let G : ℂ → ℂ := fun z ↦ (z - c)⁻¹
  let u := c.re - r
  let v := c.re + r
  let p := c.im - r
  let q := c.im + r
  have hu : u < c.re := by dsimp [u]; linarith
  have hv : c.re < v := by dsimp [v]; linarith
  have hp : p < c.im := by dsimp [p]; linarith
  have hq : c.im < q := by dsimp [q]; linarith
  have hxu : x₀ ≤ u := hx₀
  have huv : u ≤ v := by dsimp [u, v]; linarith
  have hvx : v ≤ x₁ := hx₁
  have hyp : y₀ ≤ p := hy₀
  have hpq : p ≤ q := by dsimp [p, q]; linarith
  have hqy : q ≤ y₁ := hy₁
  have hy0ne : y₀ ≠ c.im := by linarith
  have hypne : p ≠ c.im := ne_of_lt hp
  have hqne : q ≠ c.im := ne_of_gt hq
  have hy1ne : y₁ ≠ c.im := by linarith
  have hx0ne : x₀ ≠ c.re := by linarith
  have hune : u ≠ c.re := ne_of_lt hu
  have hvne : v ≠ c.re := ne_of_gt hv
  have hx1ne : x₁ ≠ c.re := by linarith
  have hgrid := rectangleBoundaryIntegral_split_three_vertical
    G x₀ u v x₁ y₀ y₁
    (intervalIntegrable_inv_sub_horizontal c hy0ne x₀ u)
    (intervalIntegrable_inv_sub_horizontal c hy0ne u v)
    (intervalIntegrable_inv_sub_horizontal c hy0ne v x₁)
    (intervalIntegrable_inv_sub_horizontal c hy1ne x₀ u)
    (intervalIntegrable_inv_sub_horizontal c hy1ne u v)
    (intervalIntegrable_inv_sub_horizontal c hy1ne v x₁)
  have hleft := rectangleBoundaryIntegral_split_three_horizontal
    G x₀ u y₀ p q y₁
    (intervalIntegrable_inv_sub_vertical c hx0ne y₀ p)
    (intervalIntegrable_inv_sub_vertical c hx0ne p q)
    (intervalIntegrable_inv_sub_vertical c hx0ne q y₁)
    (intervalIntegrable_inv_sub_vertical c hune y₀ p)
    (intervalIntegrable_inv_sub_vertical c hune p q)
    (intervalIntegrable_inv_sub_vertical c hune q y₁)
  have hmiddle := rectangleBoundaryIntegral_split_three_horizontal
    G u v y₀ p q y₁
    (intervalIntegrable_inv_sub_vertical c hune y₀ p)
    (intervalIntegrable_inv_sub_vertical c hune p q)
    (intervalIntegrable_inv_sub_vertical c hune q y₁)
    (intervalIntegrable_inv_sub_vertical c hvne y₀ p)
    (intervalIntegrable_inv_sub_vertical c hvne p q)
    (intervalIntegrable_inv_sub_vertical c hvne q y₁)
  have hright := rectangleBoundaryIntegral_split_three_horizontal
    G v x₁ y₀ p q y₁
    (intervalIntegrable_inv_sub_vertical c hvne y₀ p)
    (intervalIntegrable_inv_sub_vertical c hvne p q)
    (intervalIntegrable_inv_sub_vertical c hvne q y₁)
    (intervalIntegrable_inv_sub_vertical c hx1ne y₀ p)
    (intervalIntegrable_inv_sub_vertical c hx1ne p q)
    (intervalIntegrable_inv_sub_vertical c hx1ne q y₁)
  rw [hleft, hmiddle, hright] at hgrid
  have hL0 := rectangleBoundaryIntegral_inv_sub_eq_zero_of_right_lt_re
    c hxu hu (y₀ := y₀) (y₁ := p)
  have hL1 := rectangleBoundaryIntegral_inv_sub_eq_zero_of_right_lt_re
    c hxu hu (y₀ := p) (y₁ := q)
  have hL2 := rectangleBoundaryIntegral_inv_sub_eq_zero_of_right_lt_re
    c hxu hu (y₀ := q) (y₁ := y₁)
  have hM0 := rectangleBoundaryIntegral_inv_sub_eq_zero_of_top_lt_im
    c hyp hp (x₀ := u) (x₁ := v)
  have hM2 := rectangleBoundaryIntegral_inv_sub_eq_zero_of_im_lt_bottom
    c hqy hq (x₀ := u) (x₁ := v)
  have hR0 := rectangleBoundaryIntegral_inv_sub_eq_zero_of_re_lt_left
    c hvx hv (y₀ := y₀) (y₁ := p)
  have hR1 := rectangleBoundaryIntegral_inv_sub_eq_zero_of_re_lt_left
    c hvx hv (y₀ := p) (y₁ := q)
  have hR2 := rectangleBoundaryIntegral_inv_sub_eq_zero_of_re_lt_left
    c hvx hv (y₀ := q) (y₁ := y₁)
  have hC := rectangleBoundaryIntegral_inv_sub_center_square c r hr
  change rectangleBoundaryIntegral G x₀ x₁ y₀ y₁ = _
  change rectangleBoundaryIntegral G x₀ x₁ y₀ y₁ = _ at hgrid
  dsimp only [G] at hgrid
  rw [hL0, hL1, hL2, hM0, hC, hM2, hR0, hR1, hR2] at hgrid
  simpa using hgrid

/-- An inverse kernel centered strictly outside an ordered rectangle has zero boundary
integral.  This four-way form is convenient when summing a finite divisor. -/
theorem rectangleBoundaryIntegral_inv_sub_of_outside
    (c : ℂ) {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (hout : c.re < x₀ ∨ x₁ < c.re ∨ c.im < y₀ ∨ y₁ < c.im) :
    rectangleBoundaryIntegral (fun z : ℂ ↦ (z - c)⁻¹) x₀ x₁ y₀ y₁ = 0 := by
  rcases hout with hleft | hright | hbelow | habove
  · exact rectangleBoundaryIntegral_inv_sub_eq_zero_of_re_lt_left c hx hleft
  · exact rectangleBoundaryIntegral_inv_sub_eq_zero_of_right_lt_re c hx hright
  · exact rectangleBoundaryIntegral_inv_sub_eq_zero_of_im_lt_bottom c hy hbelow
  · exact rectangleBoundaryIntegral_inv_sub_eq_zero_of_top_lt_im c hy habove

end

end MeyerProblem.Appendix
