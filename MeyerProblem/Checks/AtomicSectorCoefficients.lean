import MeyerProblem.Atomic.SectorCoefficients
import Mathlib.Util.AssertNoSorry

/-!
# Sector coefficient regression checks
-/

namespace MeyerProblem.Checks

noncomputable section

example (h : 0 < (1 / 4 : ℝ))
    (x : MeyerSector h.le FourierEigenvalue.one) :
    (realSectorCoefficientEquiv h FourierEigenvalue.one (Or.inl rfl) x :
        EvenAtomicData (1 / 4 : ℝ)) = x.1.1.1.1 := by
  exact realSectorCoefficientEquiv_apply_coe h FourierEigenvalue.one (Or.inl rfl) x

example (h : 0 < (1 / 8 : ℝ))
    (x : MeyerSector h.le FourierEigenvalue.I) :
    (imaginarySectorCoefficientEquiv h FourierEigenvalue.I (Or.inl rfl) x :
        OddAtomicData (1 / 8 : ℝ)) = x.1.1.1.1 := by
  exact imaginarySectorCoefficientEquiv_apply_coe h FourierEigenvalue.I (Or.inl rfl) x

example (h : 0 < (3 / 8 : ℝ)) :
    Function.Injective
      (realSectorCoefficientLM h.le FourierEigenvalue.negOne) := by
  exact realSectorCoefficientLM_injective h FourierEigenvalue.negOne (Or.inr rfl)

example (h : 0 < (3 / 8 : ℝ)) :
    Function.Injective
      (imaginarySectorCoefficientLM h.le FourierEigenvalue.negI) := by
  exact imaginarySectorCoefficientLM_injective h FourierEigenvalue.negI (Or.inr rfl)

assert_no_sorry MeyerProblem.meyerSectorPhysical_apply
assert_no_sorry MeyerProblem.realSectorCoefficientLM_apply
assert_no_sorry MeyerProblem.realSectorCoefficientLM_injective
assert_no_sorry MeyerProblem.realSectorCoefficientEquiv
assert_no_sorry MeyerProblem.realSectorCoefficientEquiv_apply_coe
assert_no_sorry MeyerProblem.imaginarySectorCoefficientLM_apply
assert_no_sorry MeyerProblem.imaginarySectorCoefficientLM_injective
assert_no_sorry MeyerProblem.imaginarySectorCoefficientEquiv
assert_no_sorry MeyerProblem.imaginarySectorCoefficientEquiv_apply_coe

end

end MeyerProblem.Checks
