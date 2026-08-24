import Mathlib.Util.AssertNoSorry
import MeyerProblem.Basic
import MeyerProblem.Classification.SectorTransfer

/-!
# Sector-transfer regression checks
-/

namespace MeyerProblem.Checks

noncomputable section

open MeyerProblem.Classification

variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

example (S : Submodule ℂ V) (g : S) (hg : g ≠ 0)
    (hgen : ∀ x : S, ∃ c : ℂ, c • g = x) :
    S = Submodule.span ℂ {(g : V)} ∧ Module.finrank ℂ S = 1 :=
  ⟨submodule_eq_span_singleton_of_forall_eq_smul S g hgen,
    submodule_finrank_eq_one_of_forall_eq_smul S g hg hgen⟩

example (S : Submodule ℂ V) (hzero : ∀ x : S, x = 0) :
    S = ⊥ ∧ Module.finrank ℂ S = 0 :=
  ⟨submodule_eq_bot_of_forall_eq_zero S hzero,
    submodule_finrank_eq_zero_of_forall_eq_zero S hzero⟩

example (S : Submodule ℂ V) (e : S ≃ₗ[ℂ] W) (g : W) (hg : g ≠ 0)
    (hgen : ∀ y : W, ∃ c : ℂ, c • g = y) :
    S = Submodule.span ℂ {((e.symm g : S) : V)} ∧ Module.finrank ℂ S = 1 :=
  ⟨submodule_eq_span_singleton_of_linearEquiv S e g hgen,
    submodule_finrank_eq_one_of_linearEquiv S e g hg hgen⟩

assert_no_sorry MeyerProblem.Classification.submodule_eq_span_singleton_of_forall_eq_smul
assert_no_sorry MeyerProblem.Classification.submodule_finrank_eq_one_of_forall_eq_smul
assert_no_sorry MeyerProblem.Classification.submodule_eq_bot_of_forall_eq_zero
assert_no_sorry MeyerProblem.Classification.submodule_finrank_eq_zero_of_forall_eq_zero
assert_no_sorry MeyerProblem.Classification.submodule_eq_span_singleton_of_linearEquiv
assert_no_sorry MeyerProblem.Classification.submodule_finrank_eq_one_of_linearEquiv
assert_no_sorry MeyerProblem.Classification.submodule_eq_bot_of_linearEquiv
assert_no_sorry MeyerProblem.Classification.submodule_finrank_eq_zero_of_linearEquiv

end

end MeyerProblem.Checks
