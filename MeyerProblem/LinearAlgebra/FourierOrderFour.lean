import MeyerProblem.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Linear algebra of an operator of order four

This module packages the convention-independent algebra behind the four Fourier eigensectors.  If
a complex-linear endomorphism `F` satisfies `F ^ 4 = 1`, its four explicit character projectors
split the module into the eigenspaces with eigenvalues `1`, `-1`, `i`, and `-i`.
-/

namespace MeyerProblem

noncomputable section

/-- The four possible eigenvalues of a complex-linear operator whose fourth power is the
identity. -/
inductive FourierEigenvalue where
  | one
  | negOne
  | I
  | negI
  deriving DecidableEq, Repr

instance : Fintype FourierEigenvalue where
  elems := {.one, .negOne, .I, .negI}
  complete w := by cases w <;> simp

namespace FourierEigenvalue

/-- The complex number represented by a Fourier eigenvalue. -/
@[simp]
def value : FourierEigenvalue → ℂ
  | .one => 1
  | .negOne => -1
  | .I => Complex.I
  | .negI => -Complex.I

@[simp]
theorem value_pow_four (w : FourierEigenvalue) : w.value ^ 4 = 1 := by
  cases w <;> simp [pow_succ]

@[simp]
theorem value_ne_zero (w : FourierEigenvalue) : w.value ≠ 0 := by
  cases w <;> simp

theorem value_injective : Function.Injective value := by
  intro w z
  cases w <;> cases z <;> simp_all [Complex.ext_iff] <;> norm_num [Complex.ext_iff]

@[simp]
theorem value_inj {w z : FourierEigenvalue} : w.value = z.value ↔ w = z :=
  value_injective.eq_iff

/-- Expand a sum indexed by the four Fourier eigenvalues. -/
theorem sum_eq {A : Type*} [AddCommMonoid A] (f : FourierEigenvalue → A) :
    ∑ w, f w = f .one + f .negOne + f .I + f .negI := by
  change ∑ w ∈ ({.one, .negOne, .I, .negI} : Finset FourierEigenvalue), f w = _
  simp [add_assoc]

end FourierEigenvalue

section

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The `w`-eigenspace of a complex-linear endomorphism. -/
def FourierSector (F : Module.End ℂ V) (w : FourierEigenvalue) : Submodule ℂ V :=
  F.eigenspace w.value

@[simp]
theorem mem_fourierSector_iff {F : Module.End ℂ V} {w : FourierEigenvalue} {x : V} :
    x ∈ FourierSector F w ↔ F x = w.value • x :=
  Module.End.mem_eigenspace_iff

/-- The character projector onto the `w`-Fourier sector.

The four cases are the expansion of
`(1 / 4) * ∑ j : Fin 4, w⁻ʲ Fʲ`.
-/
def fourierProjector (F : Module.End ℂ V) : FourierEigenvalue → Module.End ℂ V
  | .one => (4 : ℂ)⁻¹ • (1 + F + F ^ 2 + F ^ 3)
  | .negOne => (4 : ℂ)⁻¹ • (1 - F + F ^ 2 - F ^ 3)
  | .I => (4 : ℂ)⁻¹ • (1 - Complex.I • F - F ^ 2 + Complex.I • F ^ 3)
  | .negI => (4 : ℂ)⁻¹ • (1 + Complex.I • F - F ^ 2 - Complex.I • F ^ 3)

/-- A character projector lands in its corresponding eigenspace when `F` has order dividing
four. -/
theorem fourierProjector_mem (F : Module.End ℂ V) (hF4 : F ^ 4 = 1)
    (w : FourierEigenvalue) (x : V) :
    fourierProjector F w x ∈ FourierSector F w := by
  have hF4x : F (F (F (F x))) = x := by
    simpa [pow_succ, Module.End.mul_apply] using
      congrArg (fun G : Module.End ℂ V ↦ G x) hF4
  rw [mem_fourierSector_iff]
  cases w <;>
    simp [fourierProjector, pow_succ, Module.End.mul_apply, hF4x] <;>
    match_scalars <;>
    norm_num [Complex.I_sq, Complex.ext_iff]

/-- A character projector is the identity on its corresponding eigenspace. -/
@[simp]
theorem fourierProjector_apply_of_mem (F : Module.End ℂ V) (w : FourierEigenvalue) {x : V}
    (hx : x ∈ FourierSector F w) :
    fourierProjector F w x = x := by
  rw [mem_fourierSector_iff] at hx
  cases w <;>
    simp_all [fourierProjector, pow_succ, Module.End.mul_apply] <;>
    match_scalars <;>
    norm_num [Complex.I_sq, Complex.ext_iff]

/-- A character projector annihilates every other Fourier eigenspace. -/
@[simp]
theorem fourierProjector_apply_of_mem_of_ne (F : Module.End ℂ V)
    {w z : FourierEigenvalue} (hwz : w ≠ z) {x : V} (hx : x ∈ FourierSector F z) :
    fourierProjector F w x = 0 := by
  rw [mem_fourierSector_iff] at hx
  cases w <;> cases z <;>
    simp_all [fourierProjector, pow_succ, Module.End.mul_apply] <;>
    match_scalars <;>
    norm_num [Complex.I_sq, Complex.ext_iff]

/-- The four character projectors sum to the identity. -/
theorem sum_fourierProjector (F : Module.End ℂ V) :
    ∑ w, fourierProjector F w = 1 := by
  ext x
  rw [FourierEigenvalue.sum_eq]
  simp [fourierProjector, pow_succ]
  module

/-- Each character projector is idempotent when `F` has order dividing four. -/
@[simp]
theorem fourierProjector_mul_self (F : Module.End ℂ V) (hF4 : F ^ 4 = 1)
    (w : FourierEigenvalue) :
    fourierProjector F w * fourierProjector F w = fourierProjector F w := by
  ext x
  rw [Module.End.mul_apply]
  exact fourierProjector_apply_of_mem F w (fourierProjector_mem F hF4 w x)

/-- Idempotence in the standard multiplicative predicate. -/
theorem fourierProjector_isIdempotentElem (F : Module.End ℂ V) (hF4 : F ^ 4 = 1)
    (w : FourierEigenvalue) :
    IsIdempotentElem (fourierProjector F w) :=
  (isIdempotentElem_iff.mpr (fourierProjector_mul_self F hF4 w))

/-- Distinct character projectors are orthogonal. -/
@[simp]
theorem fourierProjector_mul_of_ne (F : Module.End ℂ V) (hF4 : F ^ 4 = 1)
    {w z : FourierEigenvalue} (hwz : w ≠ z) :
    fourierProjector F w * fourierProjector F z = 0 := by
  ext x
  rw [Module.End.mul_apply, LinearMap.zero_apply]
  exact fourierProjector_apply_of_mem_of_ne F hwz (fourierProjector_mem F hF4 z x)

/-- The range of a character projector is exactly its Fourier eigensector. -/
theorem range_fourierProjector (F : Module.End ℂ V) (hF4 : F ^ 4 = 1)
    (w : FourierEigenvalue) :
    LinearMap.range (fourierProjector F w) = FourierSector F w := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact fourierProjector_mem F hF4 w x
  · intro x hx
    exact ⟨x, fourierProjector_apply_of_mem F w hx⟩

/-- Pointwise form of `sum_fourierProjector`. -/
theorem sum_fourierProjector_apply (F : Module.End ℂ V) (x : V) :
    ∑ w, fourierProjector F w x = x := by
  have h := congrArg (fun G : Module.End ℂ V ↦ G x) (sum_fourierProjector F)
  change (∑ w, fourierProjector F w x) = x at h
  exact h

/-- Eigenspaces belonging to distinct Fourier eigenvalues are disjoint. -/
theorem fourierSector_disjoint (F : Module.End ℂ V) {w z : FourierEigenvalue}
    (hwz : w ≠ z) :
    Disjoint (FourierSector F w) (FourierSector F z) := by
  rw [Submodule.disjoint_def]
  intro x hxw hxz
  calc
    x = fourierProjector F w x := (fourierProjector_apply_of_mem F w hxw).symm
    _ = 0 := fourierProjector_apply_of_mem_of_ne F hwz hxz

/-- The four Fourier eigensectors span the whole module. -/
theorem iSup_fourierSector_eq_top (F : Module.End ℂ V) (hF4 : F ^ 4 = 1) :
    (⨆ w, FourierSector F w) = ⊤ := by
  apply top_unique
  intro x _
  rw [← sum_fourierProjector_apply F x]
  exact Submodule.sum_mem _ fun w _ ↦
    (le_iSup (fun z ↦ FourierSector F z) w) (fourierProjector_mem F hF4 w x)

/-- Send a vector to its four projected Fourier-sector components. -/
def fourierDecomposeLM (F : Module.End ℂ V) (hF4 : F ^ 4 = 1) :
    V →ₗ[ℂ] ((w : FourierEigenvalue) → FourierSector F w) :=
  LinearMap.pi fun w ↦
    (fourierProjector F w).codRestrict (FourierSector F w)
      (fourierProjector_mem F hF4 w)

@[simp]
theorem fourierDecomposeLM_apply_coe (F : Module.End ℂ V) (hF4 : F ^ 4 = 1)
    (x : V) (w : FourierEigenvalue) :
    (fourierDecomposeLM F hF4 x w : V) = fourierProjector F w x :=
  rfl

/-- Algebraic direct decomposition into the four Fourier eigensectors.

The inverse adds the four components.  No finite-dimensionality assumption is needed.
-/
def fourierDecompositionEquiv (F : Module.End ℂ V) (hF4 : F ^ 4 = 1) :
    V ≃ₗ[ℂ] ((w : FourierEigenvalue) → FourierSector F w) :=
  LinearEquiv.mk (fourierDecomposeLM F hF4)
    (fun y ↦ ∑ w, (y w : V))
    (by
      intro x
      exact sum_fourierProjector_apply F x)
    (by
      intro y
      have hproj (w z : FourierEigenvalue) :
          fourierProjector F w (y z : V) = if w = z then (y z : V) else 0 := by
        split_ifs with h
        · subst z
          exact fourierProjector_apply_of_mem F w (y w).property
        · exact fourierProjector_apply_of_mem_of_ne F h (y z).property
      funext w
      apply Subtype.ext
      change fourierProjector F w (∑ z, (y z : V)) = (y w : V)
      rw [map_sum, FourierEigenvalue.sum_eq]
      cases w <;> simp [hproj])

@[simp]
theorem fourierDecompositionEquiv_apply_coe (F : Module.End ℂ V) (hF4 : F ^ 4 = 1)
    (x : V) (w : FourierEigenvalue) :
    (fourierDecompositionEquiv F hF4 x w : V) = fourierProjector F w x :=
  rfl

@[simp]
theorem fourierDecompositionEquiv_symm_apply (F : Module.End ℂ V) (hF4 : F ^ 4 = 1)
    (y : (w : FourierEigenvalue) → FourierSector F w) :
    (fourierDecompositionEquiv F hF4).symm y = ∑ w, (y w : V) :=
  rfl

end

end

end MeyerProblem
