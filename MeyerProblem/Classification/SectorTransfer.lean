import Mathlib.LinearAlgebra.Dimension.Finite
import MeyerProblem.Basic

/-!
# Transfer lemmas for one-dimensional and vanishing sectors

The analytic rigidity theorem classifies elements after a linear equivalence to an automorphic
series space.  These lemmas turn that elementwise statement into `eq_span`, `eq_bot`, and exact
`finrank` results for the original submodule.
-/

namespace MeyerProblem

noncomputable section

namespace Classification

variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- If every element of a submodule is a scalar multiple of one element, the submodule is its
ambient singleton span. -/
theorem submodule_eq_span_singleton_of_forall_eq_smul
    (S : Submodule ℂ V) (g : S)
    (hgen : ∀ x : S, ∃ c : ℂ, c • g = x) :
    S = Submodule.span ℂ {(g : V)} := by
  apply le_antisymm
  · intro v hv
    obtain ⟨c, hc⟩ := hgen ⟨v, hv⟩
    exact Submodule.mem_span_singleton.mpr
      ⟨c, congrArg Subtype.val hc⟩
  · apply Submodule.span_le.mpr
    intro v hv
    simpa only [Set.mem_singleton_iff] using hv ▸ g.property

/-- A nonzero generator and elementwise scalar-multiple classification give exact dimension one. -/
theorem submodule_finrank_eq_one_of_forall_eq_smul
    (S : Submodule ℂ V) (g : S) (hg : g ≠ 0)
    (hgen : ∀ x : S, ∃ c : ℂ, c • g = x) :
    Module.finrank ℂ S = 1 :=
  finrank_eq_one g hg hgen

/-- If every element of a submodule is zero, the submodule is bottom. -/
theorem submodule_eq_bot_of_forall_eq_zero
    (S : Submodule ℂ V) (hzero : ∀ x : S, x = 0) : S = ⊥ := by
  apply le_antisymm
  · intro v hv
    have hv0 := congrArg Subtype.val (hzero ⟨v, hv⟩)
    simpa using hv0
  · exact bot_le

/-- If every element of a submodule is zero, its finrank is zero. -/
theorem submodule_finrank_eq_zero_of_forall_eq_zero
    (S : Submodule ℂ V) (hzero : ∀ x : S, x = 0) :
    Module.finrank ℂ S = 0 := by
  let _ : Subsingleton S :=
    ⟨fun x y ↦ (hzero x).trans (hzero y).symm⟩
  exact Module.finrank_zero_of_subsingleton

/-- Scalar-multiple classification transfers backwards through a linear equivalence. -/
theorem submodule_eq_span_singleton_of_linearEquiv
    (S : Submodule ℂ V) (e : S ≃ₗ[ℂ] W) (g : W)
    (hgen : ∀ y : W, ∃ c : ℂ, c • g = y) :
    S = Submodule.span ℂ {((e.symm g : S) : V)} := by
  apply submodule_eq_span_singleton_of_forall_eq_smul S (e.symm g)
  intro x
  obtain ⟨c, hc⟩ := hgen (e x)
  refine ⟨c, e.injective ?_⟩
  simpa using hc

/-- A nonzero target generator gives dimension one after transfer through a linear equivalence. -/
theorem submodule_finrank_eq_one_of_linearEquiv
    (S : Submodule ℂ V) (e : S ≃ₗ[ℂ] W) (g : W) (hg : g ≠ 0)
    (hgen : ∀ y : W, ∃ c : ℂ, c • g = y) :
    Module.finrank ℂ S = 1 := by
  have hinv : e.symm g ≠ 0 := by
    intro h
    apply hg
    have := congrArg e h
    simpa using this
  apply submodule_finrank_eq_one_of_forall_eq_smul S (e.symm g) hinv
  intro x
  obtain ⟨c, hc⟩ := hgen (e x)
  refine ⟨c, e.injective ?_⟩
  simpa using hc

/-- Vanishing of the target of a linear equivalence makes the source submodule bottom. -/
theorem submodule_eq_bot_of_linearEquiv
    (S : Submodule ℂ V) (e : S ≃ₗ[ℂ] W)
    (hzero : ∀ y : W, y = 0) : S = ⊥ := by
  apply submodule_eq_bot_of_forall_eq_zero S
  intro x
  apply e.injective
  simpa using hzero (e x)

/-- Vanishing of the target of a linear equivalence gives source finrank zero. -/
theorem submodule_finrank_eq_zero_of_linearEquiv
    (S : Submodule ℂ V) (e : S ≃ₗ[ℂ] W)
    (hzero : ∀ y : W, y = 0) : Module.finrank ℂ S = 0 := by
  apply submodule_finrank_eq_zero_of_forall_eq_zero S
  intro x
  apply e.injective
  simpa using hzero (e x)

end Classification

end

end MeyerProblem
