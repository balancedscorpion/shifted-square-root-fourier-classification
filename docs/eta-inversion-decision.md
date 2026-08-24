# Eta inversion feasibility decision

Date: 20 August 2026
Toolchain: Lean `v4.34.0-rc1`, mathlib `4fae4090fac768a5f28c40290d3b3b80a1365c1a`
Status: revalidated against the pinned API and current compiled production modules.

## Question

Can the project obtain the exact additive eta-logarithm transformation used by the paper, with a
fixed branch and no hidden multiple of `2πi`?

## Decision

Reuse mathlib's multiplicative Dedekind-eta inversion theorem, identify its principal-square-root
factor with the project's right-half-plane logarithm `LogR`, and lift the resulting equality to the
product-normalized logarithm by comparing derivatives on the connected upper half-plane.  The
additive constant is fixed at `i`.

This route was selected over reproving eta inversion from the E₂/logarithmic-derivative identity.
The E₂ route remains a valid fallback, but mathlib's existing multiplicative transformation removes
an unnecessary modular-form detour once the branch equality is proved explicitly.

## Compiled evidence

Production file: [`MeyerProblem/Eta/Transformations.lean`](../MeyerProblem/Eta/Transformations.lean)

- `Eta.neg_I_mul_mem_rightHalfPlane`
- `Eta.LogR_neg_I_mul`
- `Eta.exp_half_LogR_neg_I_mul`
- `Eta.eta_S`
- `Eta.canonicalLog_S`
- `Eta.logEta_S`

The later cusp calculation in
[`MeyerProblem/Eta/CuspConstants.lean`](../MeyerProblem/Eta/CuspConstants.lean) uses these exact
additive identities to derive the three constants and `‖C₃‖ = 1 / √2`; it does not raise an
existential multiplicative eta identity to an arbitrary real power.

## Residual risk

None for the pinned toolchain. A mathlib upgrade must recheck the square-root normalization and the
base-point evaluation because either upstream API can change without altering the informal formula.
