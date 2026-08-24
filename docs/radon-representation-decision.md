# Locally finite atomic Radon representation decision

Date: 20 August 2026
Toolchain: Lean `v4.34.0-rc1`, mathlib `4fae4090fac768a5f28c40290d3b3b80a1365c1a`
Status: revalidated against the pinned API and current compiled production modules.

## Question

How should the paper's complex atomic Radon measures be represented when a shifted Dirac comb can
have infinite total variation on all of `ℝ`, while still supporting canonical integration against
every Schwartz function under the temperedness hypothesis?

## Decision

Do not use mathlib's `ComplexMeasure ℝ` as the global container: that type is globally finite and
would exclude the intended infinite combs.  Use a project-specific positive/negative coefficient
pair instead.  It determines singleton masses and support extensionally, while an honest positive
measure—the weighted sum of Dirac masses with weights equal to coefficient norms—serves as total
variation.  Its finiteness on compact sets and regularity establish the Radon properties needed by
the theorem.

Separate local finiteness from temperedness.  The base wrapper admits finite integration against
compactly supported continuous tests.  The polynomial-growth submodule
`TemperedShiftedAtomicRadonMeasure` additionally has an absolutely convergent named
`integralSchwartz`, a canonical associated tempered distribution, and an exact compact-test
agreement theorem.

Finally, impose the Fourier relation on a physical/spectral pair of these tempered Radon objects.
The resulting `RadonMeyerSpace` is linearly equivalent to the coefficient-level `MeyerSpace`, so the
classification transfers in both directions without adding a measure axiom or losing the paper's
measure-facing statement.

## Compiled evidence

Local Radon file: [`MeyerProblem/Atomic/Radon.lean`](../MeyerProblem/Atomic/Radon.lean)

- `ShiftedAtomicRadonMeasure.singletonMass`
- `ShiftedAtomicRadonMeasure.support`
- `ShiftedAtomicRadonMeasure.totalVariation`
- `ShiftedAtomicRadonMeasure.integralCompact`
- `ShiftedAtomicRadonMeasure.totalVariation_isLocallyFiniteMeasure`
- `ShiftedAtomicRadonMeasure.totalVariation_regular`

Tempered Radon file:
[`MeyerProblem/Atomic/RadonTempered.lean`](../MeyerProblem/Atomic/RadonTempered.lean)

- `TemperedShiftedAtomicRadonMeasure.linearEquivShiftedAtomicData`
- `TemperedShiftedAtomicRadonMeasure.integralSchwartz`
- `TemperedShiftedAtomicRadonMeasure.integralSchwartz_evaluation`
- `TemperedShiftedAtomicRadonMeasure.toTemperedDistribution`
- `TemperedShiftedAtomicRadonMeasure.integralSchwartz_eq_integralCompact`
- `RadonMeyerSpace.fourier_physical_eq_spectral`
- `RadonMeyerSpace.linearEquivMeyerSpace`

Classification transfer:
[`MeyerProblem/Classification/Radon.lean`](../MeyerProblem/Classification/Radon.lean)

- `Classification.temperedAtomicRadonClassification`

## Residual risk

This is deliberately a shifted-root-specific locally finite complex-measure interface, not a
general replacement for a σ-additive locally finite complex vector-measure library.  Generalizing
it would require a separate abstraction and is unnecessary for the fixed-support theorem.
