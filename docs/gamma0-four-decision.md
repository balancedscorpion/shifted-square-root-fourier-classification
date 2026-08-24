# Γ₀(4) generation and logarithmic-lift decision

Date: 20 August 2026
Toolchain: Lean `v4.34.0-rc1`, mathlib `4fae4090fac768a5f28c40290d3b3b80a1365c1a`
Status: revalidated against the pinned API and current compiled production modules.

## Questions

1. What is the smallest sufficient theorem for promoting `T`- and `U`-laws to all of `Γ₀(4)`?
2. Can one select logarithms of `cz+d` as a strict cocycle on the `SL(2,ℤ)` lift?

## Decisions

For generation, use a direct strong-induction Euclidean reduction on the lower row `(4k,d)`.  It
proves that `Γ₀(4)` is the closure of `T`, `U`, and central `-I`, and supplies the invariant-function
induction theorem needed downstream.  This avoids depending on a separate presentation of `Γ(2)`.

For real-weight branches, do not select a globally coherent classical logarithm.  Such a strict
cocycle is impossible on the `SL(2,ℤ)` lift: applying it to `(-I)²=I` forces the selected logarithm
of `-1` to be zero.  Instead, bundle the logarithm, exponential identity, multiplier, and
transformation law in a witness object whose composition and inversion operations are coherent.

## Compiled evidence

Generation file: [`MeyerProblem/Modular/Gamma0Four.lean`](../MeyerProblem/Modular/Gamma0Four.lean)

- `Modular.gamma0FourWordSubgroup_eq`
- `Modular.Gamma0Four_eq_closure_generators`
- `Modular.invariant_under_Gamma0Four`
- `Modular.invariant_under_Gamma0Four_iff`

Branch file:
[`MeyerProblem/Modular/RealWeightAutomorphy.lean`](../MeyerProblem/Modular/RealWeightAutomorphy.lean)

- `Modular.no_strict_gamma0Four_log_cocycle`
- `Modular.RealWeightAutomorphyData.comp`
- `Modular.RealWeightAutomorphyData.comp_logFactor`
- `Modular.RealWeightAutomorphyData.comp_multiplier`
- `Modular.RealWeightAutomorphyData.inv`

## Residual risk

The theta-group appendix uses a separate projective presentation. That obligation is now
discharged independently and remains outside the principal `Γ₀(4)` quotient-rigidity dependency
chain; see [`appendix-status.md`](appendix-status.md).
