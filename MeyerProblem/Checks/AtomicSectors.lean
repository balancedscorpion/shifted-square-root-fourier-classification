import MeyerProblem.Atomic.Sectors
import Mathlib.Util.AssertNoSorry

/-!
# Admissible Fourier-space and sector regression checks
-/

namespace MeyerProblem.Checks

noncomputable section

example (x : MeyerSpace (1 / 4 : ℝ) (by norm_num)) :
    meyerFourier (by norm_num)
        (meyerFourier (by norm_num)
          (meyerFourier (by norm_num) (meyerFourier (by norm_num) x))) = x := by
  exact meyerFourier_four_apply (by norm_num) x

example : MeyerSpace (1 / 8 : ℝ) (by norm_num) ≃ₗ[ℂ]
    ((w : FourierEigenvalue) → MeyerSector (theta := (1 / 8 : ℝ)) (by norm_num) w) :=
  meyerFourierDecomposition (theta := (1 / 8 : ℝ)) (by norm_num)

example (h : (0 : ℝ) ≤ 3 / 8) {x : MeyerSpace (3 / 8 : ℝ) h}
    (hx : x ∈ MeyerSector h FourierEigenvalue.I) :
    ShiftedAtomicData.reflect x.1.1 = -x.1.1 := by
  exact reflect_physical_eq_neg_of_imaginary_sector (theta := (3 / 8 : ℝ))
    h (Or.inl rfl) hx

assert_no_sorry MeyerProblem.mem_meyerSpace_iff
assert_no_sorry MeyerProblem.meyerPairFourierLM_mem
assert_no_sorry MeyerProblem.meyerFourier_pow_four
assert_no_sorry MeyerProblem.meyerProjector_range
assert_no_sorry MeyerProblem.meyerFourierDecomposition
assert_no_sorry MeyerProblem.reflect_physical_of_mem_meyerSector
assert_no_sorry MeyerProblem.reflect_physical_eq_self_of_real_sector
assert_no_sorry MeyerProblem.reflect_physical_eq_neg_of_imaginary_sector

end

end MeyerProblem.Checks
