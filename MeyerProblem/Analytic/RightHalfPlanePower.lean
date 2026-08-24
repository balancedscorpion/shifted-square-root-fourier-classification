import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The real-power branch on the right half-plane

The Gaussian and modular transformation laws use powers of `-2 * I * z` for `z` in the upper
half-plane.  Its real part is positive, so mathlib's principal complex logarithm is exactly the
branch which is real on the positive real axis.  This file names that branch and locks the basic
identities used downstream.
-/

namespace MeyerProblem

noncomputable section

open Set Complex

/-- The open right half-plane. -/
def rightHalfPlaneSet : Set ℂ := {w | 0 < w.re}

@[simp]
theorem mem_rightHalfPlaneSet_iff {w : ℂ} :
    w ∈ rightHalfPlaneSet ↔ 0 < w.re :=
  Iff.rfl

theorem rightHalfPlaneSet_subset_slitPlane :
    rightHalfPlaneSet ⊆ Complex.slitPlane := by
  intro w hw
  exact Complex.mem_slitPlane_iff.mpr (Or.inl hw)

theorem rightHalfPlane_ne_zero {w : ℂ} (hw : w ∈ rightHalfPlaneSet) : w ≠ 0 :=
  Complex.ne_zero_of_re_pos hw

/-- The logarithm on the right half-plane, normalized to be real on positive reals. -/
def LogR (w : ℂ) : ℂ := Complex.log w

theorem exp_LogR {w : ℂ} (hw : w ∈ rightHalfPlaneSet) :
    Complex.exp (LogR w) = w := by
  exact Complex.exp_log (rightHalfPlane_ne_zero hw)

theorem LogR_ofReal {x : ℝ} (hx : 0 < x) :
    LogR (x : ℂ) = (Real.log x : ℂ) := by
  exact (Complex.ofReal_log hx.le).symm

/-- Positive real rescaling is additive for the selected logarithm. -/
theorem LogR_pos_mul {c : ℝ} (hc : 0 < c) {w : ℂ}
    (hw : w ∈ rightHalfPlaneSet) :
    LogR ((c : ℂ) * w) = (Real.log c : ℂ) + LogR w := by
  exact Complex.log_ofReal_mul hc (rightHalfPlane_ne_zero hw)

theorem differentiableOn_LogR :
    DifferentiableOn ℂ LogR rightHalfPlaneSet := by
  intro w hw
  exact Complex.differentiableAt_log
    (rightHalfPlaneSet_subset_slitPlane hw) |>.differentiableWithinAt

/-- Real powers formed using the fixed right-half-plane logarithm. -/
def rightHalfPower (w : ℂ) (kappa : ℝ) : ℂ :=
  Complex.exp ((kappa : ℂ) * LogR w)

theorem rightHalfPower_eq_cpow {w : ℂ} (hw : w ∈ rightHalfPlaneSet) (kappa : ℝ) :
    rightHalfPower w kappa = w ^ (kappa : ℂ) := by
  rw [Complex.cpow_def_of_ne_zero (rightHalfPlane_ne_zero hw)]
  simp only [rightHalfPower, LogR]
  congr 1
  ring

@[simp]
theorem rightHalfPower_zero (w : ℂ) : rightHalfPower w 0 = 1 := by
  simp [rightHalfPower]

@[simp]
theorem rightHalfPower_one {w : ℂ} (hw : w ∈ rightHalfPlaneSet) :
    rightHalfPower w 1 = w := by
  rw [rightHalfPower_eq_cpow hw]
  norm_num [Complex.cpow_one]

theorem rightHalfPower_add {w : ℂ} (hw : w ∈ rightHalfPlaneSet) (a b : ℝ) :
    rightHalfPower w (a + b) = rightHalfPower w a * rightHalfPower w b := by
  simp only [rightHalfPower_eq_cpow hw, ofReal_add]
  exact Complex.cpow_add _ _ (rightHalfPlane_ne_zero hw)

theorem rightHalfPower_neg {w : ℂ} (hw : w ∈ rightHalfPlaneSet) (a : ℝ) :
    rightHalfPower w (-a) = (rightHalfPower w a)⁻¹ := by
  simp only [rightHalfPower_eq_cpow hw, ofReal_neg]
  exact Complex.cpow_neg w (a : ℂ)

theorem rightHalfPower_ne_zero {w : ℂ} (hw : w ∈ rightHalfPlaneSet) (a : ℝ) :
    rightHalfPower w a ≠ 0 := by
  rw [rightHalfPower_eq_cpow hw]
  exact (Complex.cpow_ne_zero_iff.mpr (Or.inl (rightHalfPlane_ne_zero hw)))

@[simp]
theorem norm_rightHalfPower {w : ℂ} (hw : w ∈ rightHalfPlaneSet) (a : ℝ) :
    ‖rightHalfPower w a‖ = ‖w‖ ^ a := by
  rw [rightHalfPower_eq_cpow hw, Complex.norm_cpow_real]

theorem differentiableOn_rightHalfPower (a : ℝ) :
    DifferentiableOn ℂ (fun w => rightHalfPower w a) rightHalfPlaneSet := by
  intro w hw
  apply DifferentiableAt.differentiableWithinAt
  exact ((differentiableAt_const (c := (a : ℂ))).mul
    (Complex.differentiableAt_log (rightHalfPlaneSet_subset_slitPlane hw))).cexp

/-- The Gaussian automorphy factor before taking a real power. -/
def upperToRightHalfPlane (z : UpperHalfPlane) : ℂ :=
  -2 * Complex.I * (z : ℂ)

@[simp]
theorem upperToRightHalfPlane_re (z : UpperHalfPlane) :
    (upperToRightHalfPlane z).re = 2 * z.im := by
  simp [upperToRightHalfPlane, Complex.mul_re]

theorem upperToRightHalfPlane_mem (z : UpperHalfPlane) :
    upperToRightHalfPlane z ∈ rightHalfPlaneSet := by
  rw [mem_rightHalfPlaneSet_iff, upperToRightHalfPlane_re]
  positivity

theorem upperToRightHalfPlane_ne_zero (z : UpperHalfPlane) :
    upperToRightHalfPlane z ≠ 0 :=
  rightHalfPlane_ne_zero (upperToRightHalfPlane_mem z)

end

end MeyerProblem
