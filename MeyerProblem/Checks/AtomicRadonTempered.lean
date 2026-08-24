import Mathlib.Util.AssertNoSorry
import MeyerProblem.Classification.Radon

/-!
# Tempered shifted atomic Radon regression checks
-/

namespace MeyerProblem.Checks

noncomputable section

open MeyerProblem.Classification
open scoped FourierTransform SchwartzMap

example (mu : TemperedShiftedAtomicRadonMeasure (1 / 4 : ℝ))
    (phi : SchwartzMap ℝ ℂ) :
    TemperedShiftedAtomicRadonMeasure.toTemperedDistribution (by norm_num) mu phi =
      (∑' n, (TemperedShiftedAtomicRadonMeasure.toRadonMeasure mu).pos n *
        phi (shiftedRadius (1 / 4 : ℝ) n)) +
      ∑' n, (TemperedShiftedAtomicRadonMeasure.toRadonMeasure mu).neg n *
        phi (-shiftedRadius (1 / 4 : ℝ) n) :=
  TemperedShiftedAtomicRadonMeasure.toTemperedDistribution_apply (by norm_num) mu phi

example (mu : TemperedShiftedAtomicRadonMeasure (1 / 4 : ℝ))
    (phi : SchwartzMap ℝ ℂ) :
    TemperedShiftedAtomicRadonMeasure.integralSchwartz (by norm_num) mu phi =
      (∑' n, (TemperedShiftedAtomicRadonMeasure.toRadonMeasure mu).pos n *
        phi (shiftedRadius (1 / 4 : ℝ) n)) +
      ∑' n, (TemperedShiftedAtomicRadonMeasure.toRadonMeasure mu).neg n *
        phi (-shiftedRadius (1 / 4 : ℝ) n) :=
  TemperedShiftedAtomicRadonMeasure.integralSchwartz_evaluation (by norm_num) mu phi

example (mu : TemperedShiftedAtomicRadonMeasure (1 / 4 : ℝ))
    (phi : SchwartzMap ℝ ℂ) (hphi : HasCompactSupport phi) :
    TemperedShiftedAtomicRadonMeasure.toTemperedDistribution (by norm_num) mu phi =
      (TemperedShiftedAtomicRadonMeasure.toRadonMeasure mu).integralCompact
        (ShiftedAtomicRadonMeasure.compactTestOfSchwartz phi hphi) :=
  TemperedShiftedAtomicRadonMeasure.toTemperedDistribution_apply_eq_integralCompact
    (by norm_num) mu phi hphi

example (a : ShiftedAtomicData (1 / 8 : ℝ)) :
    TemperedShiftedAtomicRadonMeasure.toTemperedDistribution (by norm_num)
        (TemperedShiftedAtomicRadonMeasure.ofShiftedAtomicData a) =
      ShiftedAtomicData.toTemperedDistribution (by norm_num) a :=
  TemperedShiftedAtomicRadonMeasure.toTemperedDistribution_ofShiftedAtomicData
    (by norm_num) a

example (mu : TemperedShiftedAtomicRadonMeasure (3 / 8 : ℝ)) :
    (TemperedShiftedAtomicRadonMeasure.toRadonMeasure mu).HasTemperedExtension (by norm_num) :=
  TemperedShiftedAtomicRadonMeasure.hasTemperedExtension (by norm_num) mu

example (mu : TemperedShiftedAtomicRadonMeasure (3 / 8 : ℝ)) :
    (TemperedShiftedAtomicRadonMeasure.toRadonMeasure mu).support ⊆
      shiftedRootSet (3 / 8 : ℝ) :=
  TemperedShiftedAtomicRadonMeasure.support_subset_shiftedRootSet mu

example (mu : TemperedShiftedAtomicRadonMeasure (3 / 8 : ℝ)) :
    MeasureTheory.IsLocallyFiniteMeasure
      (TemperedShiftedAtomicRadonMeasure.toRadonMeasure mu).totalVariation :=
  TemperedShiftedAtomicRadonMeasure.totalVariation_isLocallyFiniteMeasure (by norm_num) mu

example {theta : ℝ} (htheta : 0 ≤ theta) (x : RadonMeyerSpace theta htheta) :
    FourierTransform.fourier
        (TemperedShiftedAtomicRadonMeasure.toTemperedDistribution htheta
          (RadonMeyerSpace.physical htheta x)) =
      TemperedShiftedAtomicRadonMeasure.toTemperedDistribution htheta
        (RadonMeyerSpace.spectral htheta x) :=
  RadonMeyerSpace.fourier_physical_eq_spectral htheta x

example {theta : ℝ} (htheta : 0 ≤ theta) (x : RadonMeyerSpace theta htheta) :
    (RadonMeyerSpace.linearEquivMeyerSpace htheta).symm
        (RadonMeyerSpace.linearEquivMeyerSpace htheta x) = x :=
  (RadonMeyerSpace.linearEquivMeyerSpace htheta).symm_apply_apply x

example {theta : ℝ} (htheta : 0 ≤ theta) (x : MeyerSpace theta htheta) :
    RadonMeyerSpace.linearEquivMeyerSpace htheta
        ((RadonMeyerSpace.linearEquivMeyerSpace htheta).symm x) = x :=
  (RadonMeyerSpace.linearEquivMeyerSpace htheta).apply_symm_apply x

example {theta : ℝ} (htheta : 0 ≤ theta) (x : RadonMeyerSpace theta htheta) :
    physicalRadonMeasure htheta (RadonMeyerSpace.linearEquivMeyerSpace htheta x) =
      RadonMeyerSpace.physicalMeasure htheta x :=
  physicalRadonMeasure_linearEquivMeyerSpace htheta x

example {theta : ℝ} (htheta : 0 < theta) (htheta1 : theta < 1)
    (x : RadonMeyerSpace theta htheta.le) :=
  temperedAtomicRadonClassification htheta htheta1 x

assert_no_sorry MeyerProblem.TemperedShiftedAtomicRadonMeasure.linearEquivShiftedAtomicData
assert_no_sorry MeyerProblem.TemperedShiftedAtomicRadonMeasure.toTemperedDistribution_eq_shiftedAtomicData
assert_no_sorry MeyerProblem.TemperedShiftedAtomicRadonMeasure.toTemperedDistribution_apply
assert_no_sorry MeyerProblem.TemperedShiftedAtomicRadonMeasure.integralSchwartz_evaluation
assert_no_sorry MeyerProblem.TemperedShiftedAtomicRadonMeasure.toTemperedDistribution_ofShiftedAtomicData
assert_no_sorry MeyerProblem.TemperedShiftedAtomicRadonMeasure.hasTemperedExtension
assert_no_sorry MeyerProblem.TemperedShiftedAtomicRadonMeasure.toTemperedDistribution_isTemperedExtension
assert_no_sorry MeyerProblem.TemperedShiftedAtomicRadonMeasure.toTemperedDistribution_apply_eq_integralCompact
assert_no_sorry MeyerProblem.TemperedShiftedAtomicRadonMeasure.integralSchwartz_eq_integralCompact
assert_no_sorry MeyerProblem.TemperedShiftedAtomicRadonMeasure.support_subset_shiftedRootSet
assert_no_sorry MeyerProblem.TemperedShiftedAtomicRadonMeasure.totalVariation_isLocallyFiniteMeasure
assert_no_sorry MeyerProblem.mem_radonMeyerSpace_iff
assert_no_sorry MeyerProblem.RadonMeyerSpace.fourier_physical_eq_spectral
assert_no_sorry MeyerProblem.RadonMeyerSpace.linearEquivMeyerSpace
assert_no_sorry MeyerProblem.Classification.physicalRadonMeasure_linearEquivMeyerSpace
assert_no_sorry MeyerProblem.Classification.temperedAtomicRadonClassification

end

end MeyerProblem.Checks
