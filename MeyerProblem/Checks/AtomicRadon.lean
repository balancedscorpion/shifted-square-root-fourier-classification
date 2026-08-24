import MeyerProblem.Atomic.Radon
import Mathlib.Util.AssertNoSorry

/-!
# Locally finite atomic Radon regression checks
-/

namespace MeyerProblem.Checks

noncomputable section

open Set
open scoped CompactlySupported ENNReal SchwartzMap

example {theta : ℝ} (htheta : 0 < theta)
    (μ : ShiftedAtomicRadonMeasure theta) :
    μ.HasTemperedExtension htheta.le ↔
      PolynomialGrowth μ.pos ∧ PolynomialGrowth μ.neg :=
  μ.hasTemperedExtension_iff_polynomialGrowth htheta

example {theta : ℝ} (htheta : 0 < theta)
    (μ : ShiftedAtomicRadonMeasure theta) :
    μ.HasTemperedExtension htheta.le ↔
      ∃ a : ShiftedAtomicData theta, a.toRadonMeasure = μ :=
  μ.hasTemperedExtension_iff_exists_toRadonMeasure_eq htheta

example (μ : ShiftedAtomicRadonMeasure (1 / 4 : ℝ)) :
    μ.support =
      {x | ∃ s n, x = signedShiftedRadius (1 / 4 : ℝ) s n ∧ μ.coefficient s n ≠ 0} :=
  ShiftedAtomicRadonMeasure.support_eq_nonzero_atoms (by norm_num) μ

example (a : ShiftedAtomicData (1 / 8 : ℝ)) (s : RootSign) (n : ℕ) :
    a.toRadonMeasure.singletonMass (signedShiftedRadius (1 / 8 : ℝ) s n) =
      ShiftedAtomicData.coefficient a s n :=
  ShiftedAtomicData.toRadonMeasure_singletonMass (by norm_num) a s n

example (μ : ShiftedAtomicRadonMeasure (3 / 8 : ℝ)) {K : Set ℝ} (hK : IsCompact K) :
    μ.totalVariation K < ∞ :=
  ShiftedAtomicRadonMeasure.totalVariation_lt_top_of_isCompact (by norm_num) μ hK

example (μ : ShiftedAtomicRadonMeasure (3 / 8 : ℝ)) {K : Set ℝ} (hK : IsCompact K) :
    (μ.support ∩ K).Finite :=
  ShiftedAtomicRadonMeasure.support_inter_compact_finite (by norm_num) μ hK

example (a : ShiftedAtomicData (1 / 4 : ℝ)) (φ : SchwartzMap ℝ ℂ)
    (hφ : HasCompactSupport φ) :
    ShiftedAtomicData.toTemperedDistribution (by norm_num) a φ =
      a.toRadonMeasure.integralCompact
        (ShiftedAtomicRadonMeasure.compactTestOfSchwartz φ hφ) :=
  ShiftedAtomicData.toTemperedDistribution_apply_eq_integralCompact (by norm_num) a φ hφ

example (u : ℕ → ℂ) (f : C_c(ℝ, ℂ)) :
    (ShiftedAtomicRadonMeasure.ofEven u : ShiftedAtomicRadonMeasure (1 / 8 : ℝ)).integralCompact
        (ShiftedAtomicRadonMeasure.reflectCompactTest f) =
      (ShiftedAtomicRadonMeasure.ofEven u :
        ShiftedAtomicRadonMeasure (1 / 8 : ℝ)).integralCompact f :=
  ShiftedAtomicRadonMeasure.integralCompact_ofEven_reflect u f

example (u : ℕ → ℂ) (f : C_c(ℝ, ℂ)) :
    (ShiftedAtomicRadonMeasure.ofOdd u : ShiftedAtomicRadonMeasure (3 / 8 : ℝ)).integralCompact
        (ShiftedAtomicRadonMeasure.reflectCompactTest f) =
      -(ShiftedAtomicRadonMeasure.ofOdd u :
        ShiftedAtomicRadonMeasure (3 / 8 : ℝ)).integralCompact f :=
  ShiftedAtomicRadonMeasure.integralCompact_ofOdd_reflect u f

example : Function.Injective
    (ShiftedAtomicData.toRadonMeasure :
      ShiftedAtomicData (1 / 4 : ℝ) → ShiftedAtomicRadonMeasure (1 / 4 : ℝ)) :=
  ShiftedAtomicData.toRadonMeasure_injective

assert_no_sorry MeyerProblem.ShiftedAtomicRadonMeasure.singletonMass_signedShiftedRadius
assert_no_sorry MeyerProblem.ShiftedAtomicRadonMeasure.support_eq_nonzero_atoms
assert_no_sorry MeyerProblem.ShiftedAtomicRadonMeasure.totalVariation_lt_top_of_isCompact
assert_no_sorry MeyerProblem.ShiftedAtomicRadonMeasure.totalVariation_regular
assert_no_sorry MeyerProblem.ShiftedAtomicRadonMeasure.hasTemperedExtension_iff_polynomialGrowth
assert_no_sorry MeyerProblem.ShiftedAtomicRadonMeasure.hasTemperedExtension_iff_exists_toRadonMeasure_eq
assert_no_sorry MeyerProblem.ShiftedAtomicRadonMeasure.existsUnique_shiftedAtomicData_of_hasTemperedExtension
assert_no_sorry MeyerProblem.ShiftedAtomicRadonMeasure.compactTest_integrable_totalVariation
assert_no_sorry MeyerProblem.ShiftedAtomicRadonMeasure.integralCompact_reflect_data
assert_no_sorry MeyerProblem.ShiftedAtomicRadonMeasure.integralCompact_ofEven_reflect
assert_no_sorry MeyerProblem.ShiftedAtomicRadonMeasure.integralCompact_ofOdd_reflect
assert_no_sorry MeyerProblem.ShiftedAtomicData.toTemperedDistribution_apply_eq_integralCompact
assert_no_sorry MeyerProblem.ShiftedAtomicData.toRadonMeasure_injective

end

end MeyerProblem.Checks
