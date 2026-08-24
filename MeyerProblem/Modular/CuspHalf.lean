import MeyerProblem.Eta.CuspConstants
import MeyerProblem.Eta.GeneralizedProduct

/-!
# Algebraic factorisation at the cusp `1 / 2`

This file combines the three branch-controlled eta-logarithm identities under
`z ↦ z / (2 z + 1)`.  It isolates the exact cusp constant, the weight factor selected by
the upper-half-plane logarithm, the leading exponential with order `κ / 2 - 2 θ`, and the
remaining zero-free eta-product tail.  No assertion about extension of that tail to the closed
disk is made here.
-/

namespace MeyerProblem

noncomputable section

namespace Modular

/-- The normalized order of the generalized eta product at the cusp `1 / 2`. -/
def cuspHalfOrder (kappa theta : ℝ) : ℝ :=
  kappa / 2 - 2 * theta

theorem exponentA_add_exponentB_eq_twelve_cuspHalfOrder (kappa theta : ℝ) :
    Eta.exponentA kappa theta + Eta.exponentB kappa theta =
      12 * cuspHalfOrder kappa theta := by
  simp only [Eta.exponentA, Eta.exponentB, cuspHalfOrder]
  ring

/-- The additive constant obtained directly from the selected logarithms of `C₁`, `C₂`,
and `C₃`, before the leading term of `eta (z + 1 / 2)` is extracted. -/
def cuspHalfCombinedLogConstant (kappa theta : ℝ) : ℂ :=
  (Eta.exponentA kappa theta : ℂ) * Eta.cuspLogConstant1 +
    (Eta.exponentB kappa theta : ℂ) * Eta.cuspLogConstant2 +
      (Eta.exponentA kappa theta : ℂ) * Eta.cuspLogConstant3

/-- The exact branch-controlled product of the three cusp constants. -/
def cuspHalfCombinedConstant (kappa theta : ℝ) : ℂ :=
  Complex.exp (cuspHalfCombinedLogConstant kappa theta)

theorem cuspHalfCombinedLogConstant_eq (kappa theta : ℝ) :
    cuspHalfCombinedLogConstant kappa theta =
      ((2 * kappa - 12 * theta : ℝ) : ℂ) * (Real.log 2 : ℂ) +
        ((kappa / 6 - 2 * theta : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I := by
  simp only [cuspHalfCombinedLogConstant, Eta.exponentA, Eta.exponentB,
    Eta.cuspLogConstant1, Eta.cuspLogConstant2, Eta.cuspLogConstant3]
  push_cast
  ring

theorem cuspHalfCombinedConstant_eq_product (kappa theta : ℝ) :
    cuspHalfCombinedConstant kappa theta =
      Complex.exp ((Eta.exponentA kappa theta : ℂ) * Eta.cuspLogConstant1) *
        Complex.exp ((Eta.exponentB kappa theta : ℂ) * Eta.cuspLogConstant2) *
          Complex.exp ((Eta.exponentA kappa theta : ℂ) * Eta.cuspLogConstant3) := by
  simp only [cuspHalfCombinedConstant, cuspHalfCombinedLogConstant, Complex.exp_add]

theorem cuspHalfCombinedConstant_ne_zero (kappa theta : ℝ) :
    cuspHalfCombinedConstant kappa theta ≠ 0 :=
  Complex.exp_ne_zero _

/-- Only `C₃` contributes to the modulus of the branch constant; its `1 / √2` contribution
appears with exponent `A = 24 θ - 4 κ`. -/
theorem norm_cuspHalfCombinedConstant (kappa theta : ℝ) :
    ‖cuspHalfCombinedConstant kappa theta‖ =
      Real.exp (-(Eta.exponentA kappa theta) * Real.log 2 / 2) := by
  rw [cuspHalfCombinedConstant, Complex.norm_exp]
  congr 1
  simp only [cuspHalfCombinedLogConstant, Eta.cuspLogConstant1,
    Eta.cuspLogConstant2, Eta.cuspLogConstant3, Complex.add_re, Complex.mul_re,
    Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.sub_re,
    Complex.div_ofNat_re, Complex.I_re, Complex.I_im]
  ring

theorem norm_cuspHalfCombinedConstant_eq_rpow (kappa theta : ℝ) :
    ‖cuspHalfCombinedConstant kappa theta‖ =
      (2 : ℝ) ^ (2 * kappa - 12 * theta : ℝ) := by
  rw [norm_cuspHalfCombinedConstant, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  simp only [Eta.exponentA]
  congr 1
  ring

/-- The logarithm left after applying the three cusp identities and removing their constants and
common `(2 z + 1)^κ` factor. -/
def cuspHalfEtaLog (kappa theta : ℝ) (z : UpperHalfPlane) : ℂ :=
  (Eta.exponentA kappa theta : ℂ) * Eta.canonicalLog (z : ℂ) +
    (Eta.exponentB kappa theta : ℂ) * Eta.canonicalLog (2 * (z : ℂ)) +
      (Eta.exponentA kappa theta : ℂ) *
        Eta.canonicalLog (Eta.halfTranslate z : ℂ)

/-- The logarithm of the normalized eta tail at the cusp `1 / 2`.  The third term is evaluated at
the genuine half-translate `z + 1 / 2`. -/
def cuspHalfTailLog (kappa theta : ℝ) (z : UpperHalfPlane) : ℂ :=
  (Eta.exponentA kappa theta : ℂ) * Eta.logProduct (z : ℂ) +
    (Eta.exponentB kappa theta : ℂ) * Eta.logProduct (2 * (z : ℂ)) +
      (Eta.exponentA kappa theta : ℂ) *
        Eta.logProduct (Eta.halfTranslate z : ℂ)

/-- The normalized tail retained by the algebraic cusp-half factorization. -/
def cuspHalfNormalizedTail (kappa theta : ℝ) (z : UpperHalfPlane) : ℂ :=
  Complex.exp (cuspHalfTailLog kappa theta z)

theorem cuspHalfNormalizedTail_ne_zero (kappa theta : ℝ) (z : UpperHalfPlane) :
    cuspHalfNormalizedTail kappa theta z ≠ 0 :=
  Complex.exp_ne_zero _

/-- Splitting the eta logarithms into their leading exponentials and infinite-product tails gives
the exact cusp order.  The extra constant is the leading term of `eta (z + 1 / 2)`. -/
theorem cuspHalfEtaLog_eq (kappa theta : ℝ) (z : UpperHalfPlane) :
    cuspHalfEtaLog kappa theta z =
      (Eta.exponentA kappa theta : ℂ) * ((Real.pi : ℂ) * Complex.I / 24) +
        2 * (Real.pi : ℂ) * Complex.I * (cuspHalfOrder kappa theta : ℂ) * (z : ℂ) +
          cuspHalfTailLog kappa theta z := by
  simp only [cuspHalfEtaLog, cuspHalfTailLog, Eta.canonicalLog, Eta.logProduct,
    Eta.halfTranslate_coe, Eta.exponentA, Eta.exponentB, cuspHalfOrder]
  push_cast
  ring

/-- Exponentiated form of the preceding logarithmic splitting. -/
theorem exp_cuspHalfEtaLog_eq (kappa theta : ℝ) (z : UpperHalfPlane) :
    Complex.exp (cuspHalfEtaLog kappa theta z) =
      Complex.exp
          ((Eta.exponentA kappa theta : ℂ) * ((Real.pi : ℂ) * Complex.I / 24)) *
        Complex.exp
          (2 * (Real.pi : ℂ) * Complex.I *
            (cuspHalfOrder kappa theta : ℂ) * (z : ℂ)) *
          cuspHalfNormalizedTail kappa theta z := by
  rw [cuspHalfEtaLog_eq]
  simp only [cuspHalfNormalizedTail, Complex.exp_add]

/-- The selected logarithm really exponentiates to the cusp denominator `2 z + 1`. -/
theorem exp_cuspHalfLog (z : UpperHalfPlane) :
    Complex.exp (Eta.cuspHalfLog z) = 2 * (z : ℂ) + 1 := by
  rw [Eta.cuspHalfLog, Eta.exp_LogH, Eta.cuspHalfDenominator_coe]

/-- The exact branch-controlled transformation before the q-leading term is extracted. -/
theorem generalizedEtaProduct_sigma_branch
    (kappa theta : ℝ) (z : UpperHalfPlane) :
    Eta.generalizedEtaProduct kappa theta (Eta.sigma z) =
      cuspHalfCombinedConstant kappa theta *
        Complex.exp ((kappa : ℂ) * Eta.cuspHalfLog z) *
          Complex.exp (cuspHalfEtaLog kappa theta z) := by
  unfold Eta.generalizedEtaProduct Eta.etaRealPow
  simp only [Eta.logEta_apply, Eta.twice_coe, Eta.fourTimes_coe]
  rw [Eta.canonicalLog_sigma, Eta.canonicalLog_two_mul_sigma,
    Eta.canonicalLog_four_mul_sigma]
  simp only [cuspHalfCombinedConstant, cuspHalfCombinedLogConstant, cuspHalfEtaLog,
    ← Complex.exp_add]
  congr 1
  simp only [Eta.exponentA, Eta.exponentB]
  push_cast
  ring

/-- The complete constant after also extracting the leading term of the half-translated eta
factor. -/
def cuspHalfLeadingLogConstant (kappa theta : ℝ) : ℂ :=
  cuspHalfCombinedLogConstant kappa theta +
    (Eta.exponentA kappa theta : ℂ) * ((Real.pi : ℂ) * Complex.I / 24)

/-- The nonzero multiplicative constant in the fully normalized half-cusp factorization. -/
def cuspHalfLeadingConstant (kappa theta : ℝ) : ℂ :=
  Complex.exp (cuspHalfLeadingLogConstant kappa theta)

theorem cuspHalfLeadingLogConstant_eq (kappa theta : ℝ) :
    cuspHalfLeadingLogConstant kappa theta =
      ((2 * kappa - 12 * theta : ℝ) : ℂ) * (Real.log 2 : ℂ) -
        (theta : ℂ) * (Real.pi : ℂ) * Complex.I := by
  rw [cuspHalfLeadingLogConstant, cuspHalfCombinedLogConstant_eq]
  simp only [Eta.exponentA]
  push_cast
  ring

theorem cuspHalfLeadingConstant_ne_zero (kappa theta : ℝ) :
    cuspHalfLeadingConstant kappa theta ≠ 0 :=
  Complex.exp_ne_zero _

theorem norm_cuspHalfLeadingConstant (kappa theta : ℝ) :
    ‖cuspHalfLeadingConstant kappa theta‖ =
      (2 : ℝ) ^ (2 * kappa - 12 * theta : ℝ) := by
  rw [cuspHalfLeadingConstant, Complex.norm_exp, cuspHalfLeadingLogConstant_eq]
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-- Exact algebraic cusp-half factorization.  The middle exponential is the selected
`(2 z + 1)^κ` branch, and the next exponential displays the normalized order
`s = κ / 2 - 2 θ`. -/
theorem generalizedEtaProduct_sigma_factorization
    (kappa theta : ℝ) (z : UpperHalfPlane) :
    Eta.generalizedEtaProduct kappa theta (Eta.sigma z) =
      cuspHalfLeadingConstant kappa theta *
        Complex.exp ((kappa : ℂ) * Eta.cuspHalfLog z) *
          Complex.exp
            (2 * (Real.pi : ℂ) * Complex.I *
              (cuspHalfOrder kappa theta : ℂ) * (z : ℂ)) *
            cuspHalfNormalizedTail kappa theta z := by
  rw [generalizedEtaProduct_sigma_branch, exp_cuspHalfEtaLog_eq]
  simp only [cuspHalfLeadingConstant, cuspHalfLeadingLogConstant,
    cuspHalfCombinedConstant, Complex.exp_add]
  ring

end Modular

end

end MeyerProblem
