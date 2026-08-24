import MeyerProblem.Atomic.RadonTempered
import MeyerProblem.Classification.Main

/-!
# Classification of measure-facing admissible Radon pairs

This module transports the complete shifted-root classification from `MeyerSpace` to the
equivalent space whose physical and spectral components are explicitly locally finite tempered
shifted atomic Radon objects.
-/

namespace MeyerProblem

noncomputable section

namespace Classification

variable {theta : ℝ}

/-- Passing a measure-facing admissible pair to `MeyerSpace` preserves its physical locally finite
Radon object exactly. -/
@[simp]
theorem physicalRadonMeasure_linearEquivMeyerSpace (htheta : 0 ≤ theta)
    (x : RadonMeyerSpace theta htheta) :
    physicalRadonMeasure htheta (RadonMeyerSpace.linearEquivMeyerSpace htheta x) =
      RadonMeyerSpace.physicalMeasure htheta x := by
  apply ShiftedAtomicRadonMeasure.ext <;> rfl

/-- Passing a measure-facing admissible pair to `MeyerSpace` preserves its spectral locally finite
Radon object exactly. -/
@[simp]
theorem spectralRadonMeasure_linearEquivMeyerSpace (htheta : 0 ≤ theta)
    (x : RadonMeyerSpace theta htheta) :
    spectralRadonMeasure htheta (RadonMeyerSpace.linearEquivMeyerSpace htheta x) =
      RadonMeyerSpace.spectralMeasure htheta x := by
  apply ShiftedAtomicRadonMeasure.ext <;> rfl

/-- Roadmap gates G12/C08 in the Radon-facing formulation.  Every admissible physical/spectral
pair of polynomial-growth locally finite shifted atomic Radon objects has the same exact
three-range singleton-mass classification as its linearly equivalent element of `MeyerSpace`.
The conclusion also records support containment and local finiteness of total variation. -/
theorem temperedAtomicRadonClassification (htheta : 0 < theta) (htheta1 : theta < 1)
    (x : RadonMeyerSpace theta htheta.le) :
    ((theta ≤ 1 / 8 ∧ ∃ c d : ℂ, ∀ s n,
        (RadonMeyerSpace.physicalMeasure htheta.le x).singletonMass
            (signedShiftedRadius theta s n) =
          c * Eta.generalizedEtaCoeff (1 / 2) theta n +
            match s with
            | .positive =>
                d * (Eta.generalizedEtaCoeff (3 / 2) theta n /
                  (shiftedRadius theta n : ℂ))
            | .negative =>
                -(d * (Eta.generalizedEtaCoeff (3 / 2) theta n /
                  (shiftedRadius theta n : ℂ)))) ∨
      (1 / 8 < theta ∧ theta ≤ 3 / 8 ∧ ∃ d : ℂ, ∀ s n,
        (RadonMeyerSpace.physicalMeasure htheta.le x).singletonMass
            (signedShiftedRadius theta s n) =
          match s with
          | .positive =>
              d * (Eta.generalizedEtaCoeff (3 / 2) theta n /
                (shiftedRadius theta n : ℂ))
          | .negative =>
              -(d * (Eta.generalizedEtaCoeff (3 / 2) theta n /
                (shiftedRadius theta n : ℂ)))) ∨
      (3 / 8 < theta ∧ ∀ s n,
        (RadonMeyerSpace.physicalMeasure htheta.le x).singletonMass
            (signedShiftedRadius theta s n) = 0)) ∧
    (RadonMeyerSpace.physicalMeasure htheta.le x).support ⊆ shiftedRootSet theta ∧
    MeasureTheory.IsLocallyFiniteMeasure
      (RadonMeyerSpace.physicalMeasure htheta.le x).totalVariation := by
  rw [← physicalRadonMeasure_linearEquivMeyerSpace htheta.le x]
  exact atomicRadonClassification htheta htheta1
    (RadonMeyerSpace.linearEquivMeyerSpace htheta.le x)

end Classification

end

end MeyerProblem
