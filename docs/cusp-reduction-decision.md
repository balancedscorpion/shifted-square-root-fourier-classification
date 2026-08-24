# Γ₀(4) cusp-reduction decision

Date: 20 August 2026
Toolchain: Lean `v4.34.0-rc1`, mathlib `4fae4090fac768a5f28c40290d3b3b80a1365c1a`
Status: revalidated against the pinned API and current compiled production modules.

## Question

How should a proof quantified over every modular cusp be reduced to the three concrete charts
`∞`, `0`, and `1/2` without assuming an unavailable abstract cusp-classification theorem?

## Decision

Construct explicit reducers from an arbitrary matrix representative and split on the divisibility
of its lower-left entry:

- `4 ∣ c`: use the inverse matrix and reduce to `∞`;
- `c` odd: use `S T^(dc) g⁻¹` and reduce to `0`;
- `2 ∣ c` but `4 ∤ c`: use `σ g⁻¹` and reduce to `1/2`.

Membership of every reducer in `Γ₀(4)` is proved directly from determinant one and parity.  This
gives both an exhaustive cusp classification and a reusable induction theorem for any
`Γ₀(4)`-invariant cusp property.

## Compiled evidence

Production file:
[`MeyerProblem/Modular/CuspClassification.lean`](../MeyerProblem/Modular/CuspClassification.lean)

- `Modular.infinityCuspReducer_mem_Gamma0Four`
- `Modular.zeroCuspReducer_mem_Gamma0Four`
- `Modular.halfCuspReducer_mem_Gamma0Four`
- `Modular.slCusp_classification`
- `Modular.cusp_classification`
- `Modular.cusp_classification_mem_representatives`
- `Modular.cusp_property_of_three_representatives`

The coefficient-growth proof in
[`MeyerProblem/Modular/EtaCoefficientGrowth.lean`](../MeyerProblem/Modular/EtaCoefficientGrowth.lean)
uses this reduction to turn the three checked local cusp bounds into the all-cusps bound required by
mathlib's modular-form estimate.

## Residual risk

None for `Γ₀(4)` on the pinned toolchain. The optional theta group has different cusp widths and is
formalized independently in the appendix.
