import MeyerProblem.LinearAlgebra.FourierOrderFour
import Mathlib.Util.AssertNoSorry

/-!
# Order-four linear-algebra regression checks
-/

namespace MeyerProblem.Checks

noncomputable section

example {V : Type*} [AddCommGroup V] [Module ℂ V] (F : Module.End ℂ V)
    (x : V) :
    ∑ w : FourierEigenvalue, fourierProjector F w x = x :=
  sum_fourierProjector_apply F x

example {V : Type*} [AddCommGroup V] [Module ℂ V] (F : Module.End ℂ V)
    (hF4 : F ^ 4 = 1) :
    V ≃ₗ[ℂ] ((w : FourierEigenvalue) → FourierSector F w) :=
  fourierDecompositionEquiv F hF4

assert_no_sorry MeyerProblem.fourierProjector_mem
assert_no_sorry MeyerProblem.sum_fourierProjector
assert_no_sorry MeyerProblem.fourierProjector_mul_of_ne
assert_no_sorry MeyerProblem.iSup_fourierSector_eq_top
assert_no_sorry MeyerProblem.fourierDecompositionEquiv

end

end MeyerProblem.Checks
