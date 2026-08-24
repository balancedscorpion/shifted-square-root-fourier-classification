import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.NumberTheory.ModularForms.QExpansion

/-!
# Palomar statement: shifted square-root Fourier eigenmeasures

This file is the independently auditable statement boundary for the main theorem.  It deliberately
uses only Mathlib and describes an atomic measure by its two coefficient sequences at
`+sqrt (n + theta)` and `-sqrt (n + theta)`.  Polynomial growth is the temperedness condition, and
the Fourier law is stated directly against every Schwartz test function.

The normalized eta-product coefficients below are the Taylor coefficients of the period-one tail
of

`eta(z)^(24 theta - 4 kappa) * eta(2z)^(10 kappa - 48 theta) *
  eta(4z)^(24 theta - 4 kappa)`.

The two theorem placeholders are intentional: Comparator checks their types against the proved
declarations in `Solution.lean`.
-/

namespace MeyerProblem.Palomar

noncomputable section

open Complex
open scoped FourierTransform

/-- Coefficients at the positive and negative shifted square roots, respectively. -/
abbrev AtomicCoefficients := (ℕ → ℂ) × (ℕ → ℂ)

/-- A sequence grows at most polynomially. -/
def polynomialGrowth (a : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ,
    ∀ n : ℕ, ‖a n‖ ≤ C * ((n : ℝ) + 1) ^ N

/-- The positive point `sqrt (n + theta)` in the prescribed support container. -/
def shiftedRadius (theta : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) + theta)

/-- The action of the atomic coefficient pair on a Schwartz test function. -/
def atomicPairing (theta : ℝ) (a : AtomicCoefficients)
    (phi : SchwartzMap ℝ ℂ) : ℂ :=
  (∑' n : ℕ, a.1 n * phi (shiftedRadius theta n)) +
    ∑' n : ℕ, a.2 n * phi (-shiftedRadius theta n)

/-- Direct paper-level predicate for a tempered atomic Fourier eigenmeasure. -/
def isFourierEigenmeasure (theta : ℝ) (omega : ℂ)
    (a : AtomicCoefficients) : Prop :=
  polynomialGrowth a.1 ∧ polynomialGrowth a.2 ∧
    ∀ phi : SchwartzMap ℝ ℂ,
      atomicPairing theta a (𝓕 phi) = omega * atomicPairing theta a phi

/-- Direct paper-level predicate for a tempered atomic measure whose Fourier transform is another
tempered atomic measure in the same shifted-root support container. -/
def isAdmissibleMeasure (theta : ℝ) (a : AtomicCoefficients) : Prop :=
  polynomialGrowth a.1 ∧ polynomialGrowth a.2 ∧
    ∃ b : AtomicCoefficients,
      polynomialGrowth b.1 ∧ polynomialGrowth b.2 ∧
        ∀ phi : SchwartzMap ℝ ℂ,
          atomicPairing theta a (𝓕 phi) = atomicPairing theta b phi

/-- The logarithm of the infinite-product part of the Dedekind eta function. -/
def etaLogProduct (z : ℂ) : ℂ :=
  ∑' n : ℕ, Complex.log (1 - ModularForm.eta_q n z)

/-- The exponent of the eta factors at `z` and `4z`. -/
def etaExponentA (kappa theta : ℝ) : ℝ :=
  24 * theta - 4 * kappa

/-- The exponent of the eta factor at `2z`. -/
def etaExponentB (kappa theta : ℝ) : ℝ :=
  10 * kappa - 48 * theta

/-- The period-one tail of the branch-normalized generalized eta product. -/
def generalizedEtaTail (kappa theta : ℝ) (z : UpperHalfPlane) : ℂ :=
  Complex.exp
    ((etaExponentA kappa theta : ℂ) * etaLogProduct (z : ℂ) +
      (etaExponentB kappa theta : ℂ) * etaLogProduct (2 * (z : ℂ)) +
      (etaExponentA kappa theta : ℂ) * etaLogProduct (4 * (z : ℂ)))

/-- The canonical coefficient `c_n^(kappa, theta)` of the normalized eta-product tail. -/
def generalizedEtaCoefficient (kappa theta : ℝ) (n : ℕ) : ℂ :=
  (UpperHalfPlane.qExpansion 1 (generalizedEtaTail kappa theta)).coeff n

/-- Coefficients of the even self-Fourier eta-product generator. -/
def evenGeneratorCoefficients (theta : ℝ) : AtomicCoefficients :=
  (generalizedEtaCoefficient (1 / 2) theta,
    generalizedEtaCoefficient (1 / 2) theta)

/-- Coefficients of the odd `-i`-Fourier eta-product generator. -/
def oddGeneratorCoefficients (theta : ℝ) : AtomicCoefficients :=
  (fun n => generalizedEtaCoefficient (3 / 2) theta n /
      (shiftedRadius theta n : ℂ),
    fun n => -(generalizedEtaCoefficient (3 / 2) theta n /
      (shiftedRadius theta n : ℂ)))

/-- The span of all coefficient pairs satisfying the direct Fourier eigenmeasure predicate. -/
def fourierEigenmeasureSpace (theta : ℝ) (omega : ℂ) :
    Submodule ℂ AtomicCoefficients :=
  Submodule.span ℂ {a | isFourierEigenmeasure theta omega a}

/-- The span of all coefficient pairs satisfying the direct same-container admissibility
predicate. -/
def admissibleMeasureSpace (theta : ℝ) : Submodule ℂ AtomicCoefficients :=
  Submodule.span ℂ {a | isAdmissibleMeasure theta a}

/-- Theorem 1.1, in direct coefficient/measure language.  In the surviving sectors every
eigenmeasure has a unique scalar coefficient against the displayed eta-product generator; outside
the threshold the sector contains only zero. -/
theorem shiftedSquareRootClassification (theta : ℝ)
    (htheta : 0 < theta) (htheta1 : theta < 1) :
    (∀ a : AtomicCoefficients,
      isFourierEigenmeasure theta 1 a ↔
        if theta ≤ 1 / 8 then
          ∃! c : ℂ, a = c • evenGeneratorCoefficients theta
        else a = 0) ∧
    (∀ a : AtomicCoefficients,
      isFourierEigenmeasure theta (-1) a ↔ a = 0) ∧
    (∀ a : AtomicCoefficients,
      isFourierEigenmeasure theta Complex.I a ↔ a = 0) ∧
    (∀ a : AtomicCoefficients,
      isFourierEigenmeasure theta (-Complex.I) a ↔
        if theta ≤ 3 / 8 then
          ∃! c : ℂ, a = c • oddGeneratorCoefficients theta
        else a = 0) := by
  sorry

/-- Finite-dimensionality of the full same-container admissible measure space, together with the
exact dimensions of that space and all four Fourier sectors in the source range
`0 < theta < 1`. -/
theorem shiftedSquareRootDimensionFormula (theta : ℝ)
    (htheta : 0 < theta) (htheta1 : theta < 1) :
    Module.Finite ℂ (admissibleMeasureSpace theta) ∧
    Module.finrank ℂ (fourierEigenmeasureSpace theta 1) =
        (if theta ≤ 1 / 8 then 1 else 0) ∧
    Module.finrank ℂ (fourierEigenmeasureSpace theta (-1)) = 0 ∧
    Module.finrank ℂ (fourierEigenmeasureSpace theta Complex.I) = 0 ∧
    Module.finrank ℂ (fourierEigenmeasureSpace theta (-Complex.I)) =
        (if theta ≤ 3 / 8 then 1 else 0) ∧
    Module.finrank ℂ (admissibleMeasureSpace theta) =
      if theta ≤ 1 / 8 then 2 else if theta ≤ 3 / 8 then 1 else 0 := by
  sorry

end

end MeyerProblem.Palomar
