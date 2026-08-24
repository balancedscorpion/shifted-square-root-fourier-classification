import MeyerProblem.Basic

/-!
# Fourier normalisation

This file fixes the Fourier-transform convention used throughout the project.  Mathlib's real
Fourier transform has kernel `exp (-2 * π * I * ⟨x, ξ⟩)`.  With that convention, applying
the Fourier transform twice is reflection through the origin and applying it four times is the
identity.

The reflection of a tempered distribution is defined by duality from reflection of its Schwartz
test function.  Keeping both reflection operators as continuous linear maps makes the convention
available to later algebraic constructions without introducing a second Fourier-transform
instance or notation.
-/

namespace MeyerProblem

noncomputable section

open scoped FourierTransform

/-- Reflection through the origin on complex-valued Schwartz functions on `ℝ`. -/
def schwartzReflectionCLM : SchwartzMap ℝ ℂ →L[ℂ] SchwartzMap ℝ ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv

@[simp]
theorem schwartzReflectionCLM_apply (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    schwartzReflectionCLM f x = f (-x) := by
  rfl

@[simp]
theorem schwartzReflectionCLM_involutive (f : SchwartzMap ℝ ℂ) :
    schwartzReflectionCLM (schwartzReflectionCLM f) = f := by
  ext x
  simp

/-- Reflection through the origin on complex-valued tempered distributions on `ℝ`.

The definition is the transpose of `schwartzReflectionCLM`: it sends `T` to the functional
`φ ↦ T (φ ∘ (-id))`.
-/
def temperedReflectionCLM :
    TemperedDistribution ℝ ℂ →L[ℂ] TemperedDistribution ℝ ℂ :=
  PointwiseConvergenceCLM.precomp ℂ schwartzReflectionCLM

@[simp]
theorem temperedReflectionCLM_apply (T : TemperedDistribution ℝ ℂ)
    (f : SchwartzMap ℝ ℂ) :
    temperedReflectionCLM T f = T (schwartzReflectionCLM f) :=
  rfl

@[simp]
theorem temperedReflectionCLM_involutive (T : TemperedDistribution ℝ ℂ) :
    temperedReflectionCLM (temperedReflectionCLM T) = T := by
  ext f
  simp

@[simp]
theorem temperedReflectionCLM_delta (x : ℝ) :
    temperedReflectionCLM (TemperedDistribution.delta x) = TemperedDistribution.delta (-x) := by
  ext f
  simp [TemperedDistribution.delta_apply]

/-- Under mathlib's pinned Fourier convention, Fourier transform squared is reflection on
Schwartz functions. -/
theorem schwartz_fourier_sq_eq_reflection (f : SchwartzMap ℝ ℂ) :
    𝓕 (𝓕 f) = schwartzReflectionCLM f := by
  have h : f = schwartzReflectionCLM (𝓕 (𝓕 f)) := by
    simpa [schwartzReflectionCLM] using
      (SchwartzMap.fourierInv_apply_eq (𝓕 f))
  calc
    𝓕 (𝓕 f) = schwartzReflectionCLM (schwartzReflectionCLM (𝓕 (𝓕 f))) := by
      rw [schwartzReflectionCLM_involutive]
    _ = schwartzReflectionCLM f := (congrArg schwartzReflectionCLM h).symm

/-- Under mathlib's pinned Fourier convention, Fourier transform squared is reflection on
tempered distributions. -/
theorem fourier_sq_eq_reflection (T : TemperedDistribution ℝ ℂ) :
    𝓕 (𝓕 T) = temperedReflectionCLM T := by
  ext f
  simp only [TemperedDistribution.fourier_apply, temperedReflectionCLM_apply,
    schwartz_fourier_sq_eq_reflection]

/-- Four applications of the Fourier transform are the identity on complex-valued tempered
distributions on `ℝ`. -/
theorem fourier_pow_four (T : TemperedDistribution ℝ ℂ) :
    𝓕 (𝓕 (𝓕 (𝓕 T))) = T := by
  calc
    𝓕 (𝓕 (𝓕 (𝓕 T))) = temperedReflectionCLM (𝓕 (𝓕 T)) :=
      fourier_sq_eq_reflection _
    _ = temperedReflectionCLM (temperedReflectionCLM T) :=
      congrArg temperedReflectionCLM (fourier_sq_eq_reflection T)
    _ = T := temperedReflectionCLM_involutive T

end

end MeyerProblem
