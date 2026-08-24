import MeyerProblem.Eta.RealPowers

/-!
# The generalized eta product

This file defines the zero-free product used by the shifted square-root classification and proves
its elementary exponent identities, holomorphy, and exact translation law.  The Fricke law is
added on top of the exact logarithmic inversion theorem.
-/

namespace MeyerProblem

noncomputable section

open Complex Set
open scoped Manifold

namespace Eta

/-- The exponent of the eta factors at `z` and `4z`. -/
def exponentA (kappa theta : ℝ) : ℝ :=
  24 * theta - 4 * kappa

/-- The exponent of the eta factor at `2z`. -/
def exponentB (kappa theta : ℝ) : ℝ :=
  10 * kappa - 48 * theta

theorem two_exponentA_add_exponentB (kappa theta : ℝ) :
    2 * exponentA kappa theta + exponentB kappa theta = 2 * kappa := by
  simp only [exponentA, exponentB]
  ring

theorem five_exponentA_add_two_exponentB (kappa theta : ℝ) :
    5 * exponentA kappa theta + 2 * exponentB kappa theta = 24 * theta := by
  simp only [exponentA, exponentB]
  ring

theorem exponentA_add_half_exponentB (kappa theta : ℝ) :
    exponentA kappa theta + exponentB kappa theta / 2 = kappa := by
  simp only [exponentA, exponentB]
  ring

theorem exponentA_add_exponentB (kappa theta : ℝ) :
    exponentA kappa theta + exponentB kappa theta = 6 * kappa - 24 * theta := by
  simp only [exponentA, exponentB]
  ring

/-- Multiplication of an upper-half-plane parameter by two. -/
def twice (z : UpperHalfPlane) : UpperHalfPlane :=
  ⟨2 * (z : ℂ), by simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 2) z.im_pos⟩

/-- Multiplication of an upper-half-plane parameter by four. -/
def fourTimes (z : UpperHalfPlane) : UpperHalfPlane :=
  ⟨4 * (z : ℂ), by simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 4) z.im_pos⟩

@[simp]
theorem twice_coe (z : UpperHalfPlane) : (twice z : ℂ) = 2 * (z : ℂ) :=
  rfl

@[simp]
theorem fourTimes_coe (z : UpperHalfPlane) : (fourTimes z : ℂ) = 4 * (z : ℂ) :=
  rfl

/-- The branch-controlled generalized eta product
`eta(z)^A eta(2z)^B eta(4z)^A`. -/
def generalizedEtaProduct (kappa theta : ℝ) (z : UpperHalfPlane) : ℂ :=
  etaRealPow (exponentA kappa theta) z *
    etaRealPow (exponentB kappa theta) (twice z) *
      etaRealPow (exponentA kappa theta) (fourTimes z)

theorem generalizedEtaProduct_ne_zero (kappa theta : ℝ) (z : UpperHalfPlane) :
    generalizedEtaProduct kappa theta z ≠ 0 := by
  exact mul_ne_zero
    (mul_ne_zero (etaRealPow_ne_zero _ _) (etaRealPow_ne_zero _ _))
    (etaRealPow_ne_zero _ _)

theorem twice_vadd_one (z : UpperHalfPlane) :
    twice ((1 : ℝ) +ᵥ z) = (2 : ℝ) +ᵥ twice z := by
  apply UpperHalfPlane.ext
  simp only [twice_coe, UpperHalfPlane.coe_vadd]
  push_cast
  ring

theorem fourTimes_vadd_one (z : UpperHalfPlane) :
    fourTimes ((1 : ℝ) +ᵥ z) = (4 : ℝ) +ᵥ fourTimes z := by
  apply UpperHalfPlane.ext
  simp only [fourTimes_coe, UpperHalfPlane.coe_vadd]
  push_cast
  ring

/-- The level-four Fricke involution, expressed through eta inversion. -/
def frickeFour (z : UpperHalfPlane) : UpperHalfPlane :=
  inversion (fourTimes z)

@[simp]
theorem frickeFour_coe (z : UpperHalfPlane) :
    (frickeFour z : ℂ) = -1 / (4 * (z : ℂ)) :=
  rfl

@[simp]
theorem frickeFour_involutive (z : UpperHalfPlane) :
    frickeFour (frickeFour z) = z := by
  apply UpperHalfPlane.ext
  simp only [frickeFour_coe]
  field_simp [z.ne_zero]

theorem twice_frickeFour (z : UpperHalfPlane) :
    twice (frickeFour z) = inversion (twice z) := by
  apply UpperHalfPlane.ext
  simp only [twice_coe, frickeFour_coe, inversion_coe]
  field_simp [z.ne_zero]
  ring

theorem fourTimes_frickeFour (z : UpperHalfPlane) :
    fourTimes (frickeFour z) = inversion z := by
  apply UpperHalfPlane.ext
  simp only [fourTimes_coe, frickeFour_coe, inversion_coe]
  field_simp [z.ne_zero]

/-- Exact `T` law for the generalized eta product. -/
theorem generalizedEtaProduct_vadd_one (kappa theta : ℝ) (z : UpperHalfPlane) :
    generalizedEtaProduct kappa theta ((1 : ℝ) +ᵥ z) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * theta) *
        generalizedEtaProduct kappa theta z := by
  rw [generalizedEtaProduct, generalizedEtaProduct, twice_vadd_one, fourTimes_vadd_one,
    etaRealPow_vadd_one]
  have htwo := etaRealPow_vadd_nat (exponentB kappa theta) 2 (twice z)
  have hfour := etaRealPow_vadd_nat (exponentA kappa theta) 4 (fourTimes z)
  norm_num only [Nat.cast_ofNat] at htwo hfour
  rw [htwo, hfour]
  have hphase :
      Complex.exp ((exponentA kappa theta : ℂ) *
          ((Real.pi : ℂ) * Complex.I / 12)) *
          Complex.exp ((exponentB kappa theta : ℂ) * 2 *
            ((Real.pi : ℂ) * Complex.I / 12)) *
          Complex.exp ((exponentA kappa theta : ℂ) * 4 *
            ((Real.pi : ℂ) * Complex.I / 12)) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * theta) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [exponentA, exponentB]
    push_cast
    ring
  calc
    _ =
        (Complex.exp ((exponentA kappa theta : ℂ) *
            ((Real.pi : ℂ) * Complex.I / 12)) *
          Complex.exp ((exponentB kappa theta : ℂ) * 2 *
            ((Real.pi : ℂ) * Complex.I / 12)) *
          Complex.exp ((exponentA kappa theta : ℂ) * 4 *
            ((Real.pi : ℂ) * Complex.I / 12))) *
          (etaRealPow (exponentA kappa theta) z *
            etaRealPow (exponentB kappa theta) (twice z) *
            etaRealPow (exponentA kappa theta) (fourTimes z)) := by ring
    _ = _ := by rw [hphase]

/-- Exact `W₄` law for the generalized eta product in the paper's section *Real powers of eta
and exact automorphy*. -/
theorem generalizedEtaProduct_frickeFour (kappa theta : ℝ) (z : UpperHalfPlane) :
    generalizedEtaProduct kappa theta (frickeFour z) =
      rightHalfPower (upperToRightHalfPlane z) kappa *
        generalizedEtaProduct kappa theta z := by
  rw [generalizedEtaProduct, generalizedEtaProduct, twice_frickeFour,
    fourTimes_frickeFour, frickeFour, etaRealPow_S, etaRealPow_S, etaRealPow_S]
  have hw := upperToRightHalfPlane_mem z
  have hfourArg :
      -Complex.I * (fourTimes z : ℂ) = 2 * upperToRightHalfPlane z := by
    simp only [fourTimes_coe, upperToRightHalfPlane]
    ring
  have htwoArg :
      -Complex.I * (twice z : ℂ) = upperToRightHalfPlane z := by
    simp only [twice_coe, upperToRightHalfPlane]
    ring
  have honeArg :
      -Complex.I * (z : ℂ) = (1 / 2 : ℂ) * upperToRightHalfPlane z := by
    simp only [upperToRightHalfPlane]
    ring
  have hphase :
      rightHalfPower (-Complex.I * (fourTimes z : ℂ))
          (exponentA kappa theta / 2) *
        rightHalfPower (-Complex.I * (twice z : ℂ))
          (exponentB kappa theta / 2) *
        rightHalfPower (-Complex.I * (z : ℂ))
          (exponentA kappa theta / 2) =
        rightHalfPower (upperToRightHalfPlane z) kappa := by
    rw [hfourArg, htwoArg, honeArg]
    unfold rightHalfPower
    have hlogTwo :
        LogR (2 * upperToRightHalfPlane z) =
          (Real.log 2 : ℂ) + LogR (upperToRightHalfPlane z) := by
      convert LogR_pos_mul (c := (2 : ℝ)) (by norm_num) hw using 1
      all_goals norm_num
    have hlogHalf :
        LogR ((1 / 2 : ℂ) * upperToRightHalfPlane z) =
          (Real.log (1 / 2 : ℝ) : ℂ) + LogR (upperToRightHalfPlane z) := by
      convert LogR_pos_mul (c := (1 / 2 : ℝ)) (by norm_num) hw using 1
      all_goals norm_num
    rw [hlogTwo, hlogHalf]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [show Real.log (1 / 2 : ℝ) = -Real.log 2 by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]]
    simp only [exponentA, exponentB]
    push_cast
    ring
  calc
    _ =
        (rightHalfPower (-Complex.I * (fourTimes z : ℂ))
            (exponentA kappa theta / 2) *
          rightHalfPower (-Complex.I * (twice z : ℂ))
            (exponentB kappa theta / 2) *
          rightHalfPower (-Complex.I * (z : ℂ))
            (exponentA kappa theta / 2)) *
          (etaRealPow (exponentA kappa theta) z *
            etaRealPow (exponentB kappa theta) (twice z) *
            etaRealPow (exponentA kappa theta) (fourTimes z)) := by ring
    _ = _ := by rw [hphase]

/-- Complex-plane expression underlying the generalized eta product. -/
def generalizedEtaProductOn (kappa theta : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((exponentA kappa theta : ℂ) * canonicalLog z) *
    Complex.exp ((exponentB kappa theta : ℂ) * canonicalLog (2 * z)) *
      Complex.exp ((exponentA kappa theta : ℂ) * canonicalLog (4 * z))

/-- The logarithm of the infinite-product part of eta, with its leading exponential removed. -/
def logProduct (z : ℂ) : ℂ :=
  ∑' n : ℕ, Complex.log (1 - ModularForm.eta_q n z)

/-- The product tail of the generalized eta product after removing its leading `q^theta`
factor. -/
def generalizedEtaTailOn (kappa theta : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (
    (exponentA kappa theta : ℂ) * logProduct z +
      (exponentB kappa theta : ℂ) * logProduct (2 * z) +
        (exponentA kappa theta : ℂ) * logProduct (4 * z))

@[simp]
theorem generalizedEtaProductOn_coe (kappa theta : ℝ) (z : UpperHalfPlane) :
    generalizedEtaProductOn kappa theta z = generalizedEtaProduct kappa theta z := by
  rfl

/-- Exact logarithmic q-product, including the leading exponent `theta`. -/
theorem generalizedEtaProduct_eq_leading_mul_tail
    (kappa theta : ℝ) (z : UpperHalfPlane) :
    generalizedEtaProduct kappa theta z =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * theta * (z : ℂ)) *
        generalizedEtaTailOn kappa theta z := by
  rw [← generalizedEtaProductOn_coe]
  unfold generalizedEtaProductOn generalizedEtaTailOn
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  unfold canonicalLog logProduct
  simp only [exponentA, exponentB]
  push_cast
  ring

theorem generalizedEtaTailOn_ne_zero (kappa theta : ℝ) (z : ℂ) :
    generalizedEtaTailOn kappa theta z ≠ 0 :=
  Complex.exp_ne_zero _

theorem differentiableOn_generalizedEtaProductOn (kappa theta : ℝ) :
    DifferentiableOn ℂ (generalizedEtaProductOn kappa theta)
      UpperHalfPlane.upperHalfPlaneSet := by
  have hscale (c : ℝ) (hc : 0 < c) :
      DifferentiableOn ℂ (fun z : ℂ ↦ canonicalLog ((c : ℂ) * z))
        UpperHalfPlane.upperHalfPlaneSet := by
    exact differentiableOn_canonicalLog.comp
      (by fun_prop)
      (by
        intro z hz
        change 0 < (((c : ℂ) * z).im)
        simpa [Complex.mul_im] using mul_pos hc hz)
  have h0 : DifferentiableOn ℂ
      (fun z : ℂ ↦ canonicalLog z) UpperHalfPlane.upperHalfPlaneSet :=
    differentiableOn_canonicalLog
  have h2 := hscale 2 (by norm_num)
  have h4 := hscale 4 (by norm_num)
  unfold generalizedEtaProductOn
  exact (((differentiableOn_const _).mul h0).cexp.mul
    (((differentiableOn_const _).mul h2).cexp)).mul
      (((differentiableOn_const _).mul h4).cexp)

/-- Holomorphy of the generalized eta product on the upper-half-plane manifold. -/
theorem mdifferentiable_generalizedEtaProduct (kappa theta : ℝ) :
    MDiff (generalizedEtaProduct kappa theta) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine (differentiableOn_generalizedEtaProductOn kappa theta).congr ?_
  intro z hz
  simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  exact (generalizedEtaProductOn_coe kappa theta ⟨z, hz⟩).symm

end Eta

end

end MeyerProblem
