import MeyerProblem.Analytic.RightHalfPlanePower
import MeyerProblem.Eta.Transformations

/-!
# Real powers of the Dedekind eta function

The exponent is applied to the product-normalized logarithm from `Eta.CanonicalLog`.  Thus these
powers retain a single holomorphic branch for every real exponent, including negative and
fractional exponents.
-/

namespace MeyerProblem

noncomputable section

open Complex Set
open scoped Manifold

namespace Eta

/-- The branch-controlled real power of eta on the upper half-plane. -/
def etaRealPow (r : ℝ) (z : UpperHalfPlane) : ℂ :=
  Complex.exp ((r : ℂ) * logEta z)

@[simp]
theorem etaRealPow_zero (z : UpperHalfPlane) : etaRealPow 0 z = 1 := by
  simp [etaRealPow]

@[simp]
theorem etaRealPow_one (z : UpperHalfPlane) :
    etaRealPow 1 z = ModularForm.eta z := by
  rw [etaRealPow]
  norm_num
  exact exp_logEta z

theorem etaRealPow_ne_zero (r : ℝ) (z : UpperHalfPlane) :
    etaRealPow r z ≠ 0 := by
  exact Complex.exp_ne_zero _

/-- Addition of real exponents becomes multiplication without any branch side condition. -/
theorem etaRealPow_add (r s : ℝ) (z : UpperHalfPlane) :
    etaRealPow (r + s) z = etaRealPow r z * etaRealPow s z := by
  rw [etaRealPow, etaRealPow, etaRealPow]
  rw [show (((r + s : ℝ) : ℂ) * logEta z) =
      (r : ℂ) * logEta z + (s : ℂ) * logEta z by
        push_cast
        ring,
    Complex.exp_add]

@[simp]
theorem etaRealPow_neg (r : ℝ) (z : UpperHalfPlane) :
    etaRealPow (-r) z = (etaRealPow r z)⁻¹ := by
  rw [etaRealPow, etaRealPow, ofReal_neg]
  rw [show -(r : ℂ) * logEta z = -((r : ℂ) * logEta z) by ring,
    Complex.exp_neg]

theorem etaRealPow_sub (r s : ℝ) (z : UpperHalfPlane) :
    etaRealPow (r - s) z = etaRealPow r z / etaRealPow s z := by
  rw [sub_eq_add_neg, etaRealPow_add, etaRealPow_neg, div_eq_mul_inv]

/-- The selected eta power is holomorphic as a function on the upper-half-plane manifold. -/
theorem mdifferentiable_etaRealPow (r : ℝ) :
    MDiff (etaRealPow r) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hinner : DifferentiableOn ℂ
      (fun z : ℂ ↦ (r : ℂ) * canonicalLog z)
      UpperHalfPlane.upperHalfPlaneSet :=
    (differentiableOn_const (r : ℂ)).mul differentiableOn_canonicalLog
  refine hinner.cexp.congr ?_
  intro z hz
  simp only [Function.comp_apply, etaRealPow, logEta_apply,
    UpperHalfPlane.ofComplex_apply_of_im_pos hz]

/-- Exact logarithmic q-product form of the selected real power. -/
theorem etaRealPow_qProduct (r : ℝ) (z : UpperHalfPlane) :
    etaRealPow r z =
      Complex.exp ((r : ℂ) * ((Real.pi : ℂ) * Complex.I * (z : ℂ) / 12)) *
        Complex.exp ((r : ℂ) *
          ∑' n : ℕ, Complex.log (1 - ModularForm.eta_q n (z : ℂ))) := by
  rw [etaRealPow, logEta, canonicalLog, mul_add, Complex.exp_add]

/-- The exact translation law, expressed using the natural real translation action on the upper
half-plane. -/
theorem etaRealPow_vadd_one (r : ℝ) (z : UpperHalfPlane) :
    etaRealPow r ((1 : ℝ) +ᵥ z) =
      Complex.exp ((r : ℂ) * ((Real.pi : ℂ) * Complex.I / 12)) * etaRealPow r z := by
  rw [etaRealPow, etaRealPow]
  simp only [logEta_apply]
  change Complex.exp ((r : ℂ) * canonicalLog ((1 : ℂ) + (z : ℂ))) = _
  rw [add_comm (1 : ℂ) (z : ℂ)]
  rw [canonicalLog_add_one]
  rw [mul_add, Complex.exp_add]
  rw [mul_comm]

/-- Iterated translation law for a nonnegative integral shift. -/
theorem etaRealPow_vadd_nat (r : ℝ) (n : ℕ) (z : UpperHalfPlane) :
    etaRealPow r ((n : ℝ) +ᵥ z) =
      Complex.exp ((r : ℂ) * (n : ℂ) *
        ((Real.pi : ℂ) * Complex.I / 12)) * etaRealPow r z := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show ((n + 1 : ℕ) : ℝ) +ᵥ z =
          (1 : ℝ) +ᵥ ((n : ℝ) +ᵥ z) by
            apply UpperHalfPlane.ext
            simp only [Nat.cast_add, Nat.cast_one, UpperHalfPlane.coe_vadd]
            push_cast
            ring,
        etaRealPow_vadd_one, ih]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring

/-- Complex-plane form of the exact translation law. -/
theorem exp_mul_canonicalLog_add_one (r : ℝ) (z : ℂ) :
    Complex.exp ((r : ℂ) * canonicalLog (z + 1)) =
      Complex.exp ((r : ℂ) * ((Real.pi : ℂ) * Complex.I / 12)) *
        Complex.exp ((r : ℂ) * canonicalLog z) := by
  rw [canonicalLog_add_one, mul_add, Complex.exp_add]
  rw [mul_comm]

/-- The inversion `z ↦ -1/z` as a self-map of the upper half-plane. -/
def inversion (z : UpperHalfPlane) : UpperHalfPlane :=
  ⟨-1 / (z : ℂ), by
    simpa only [Nat.cast_one] using UpperHalfPlane.im_pnat_div_pos 1 z⟩

@[simp]
theorem inversion_coe (z : UpperHalfPlane) :
    (inversion z : ℂ) = -1 / (z : ℂ) :=
  rfl

@[simp]
theorem inversion_involutive (z : UpperHalfPlane) : inversion (inversion z) = z := by
  apply UpperHalfPlane.ext
  simp only [inversion_coe]
  field_simp [z.ne_zero]

/-- Exact inversion law for arbitrary real eta powers. -/
theorem etaRealPow_S (r : ℝ) (z : UpperHalfPlane) :
    etaRealPow r (inversion z) =
      rightHalfPower (-Complex.I * (z : ℂ)) (r / 2) * etaRealPow r z := by
  rw [etaRealPow, etaRealPow]
  simp only [logEta_apply, inversion_coe]
  rw [canonicalLog_S]
  rw [mul_add, Complex.exp_add, rightHalfPower]
  have hhalf :
      (r : ℂ) * ((1 / 2 : ℂ) * LogR (-Complex.I * (z : ℂ))) =
        (((r / 2 : ℝ) : ℂ) * LogR (-Complex.I * (z : ℂ))) := by
    push_cast
    ring
  rw [hhalf]
  ring

end Eta

end

end MeyerProblem
