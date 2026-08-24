# Fourier normalization and logarithm branches

This note is the convention lock between the paper and the Lean implementation. The executable
theorems cited below are authoritative if prose and code ever disagree.

## Fourier transform and reflection

Mathlib's real Fourier transform uses the kernel

```text
exp(-2 * pi * i * x * xi).
```

Accordingly, two transforms reflect a Schwartz function or tempered distribution through the
origin, and four transforms are the identity. Lean records these facts as
`MeyerProblem.schwartz_fourier_sq_eq_reflection`,
`MeyerProblem.fourier_sq_eq_reflection`, and `MeyerProblem.fourier_pow_four` in
[`FourierNormalization.lean`](../MeyerProblem/FourierNormalization.lean). The four sector values
are represented by `MeyerProblem.FourierEigenvalue` in
[`FourierOrderFour.lean`](../MeyerProblem/LinearAlgebra/FourierOrderFour.lean):

| Lean constructor | Complex value | Parity forced by the square |
|---|---:|---|
| `.one` | `1` | even |
| `.negOne` | `-1` | even |
| `.I` | `i` | odd |
| `.negI` | `-i` | odd |

The paper's surviving odd sector is `.negI`, not `.I`.

## Gaussian normalization

For `z` in the upper half-plane, Lean uses

```text
g_z(x)     = exp(2 * pi * i * z * x^2)
g_z^odd(x) = x * exp(2 * pi * i * z * x^2).
```

These are the bundled Schwartz maps `MeyerProblem.Gaussian.gaussian` and
`MeyerProblem.Gaussian.oddGaussian` in
[`Gaussian/Schwartz.lean`](../MeyerProblem/Gaussian/Schwartz.lean). Put
`z' = -1 / (4z)` and `w = -2iz`. Since `Re(w) > 0`, the selected power is

```text
w^r := exp(r * LogR(w)),
```

where `LogR` is the principal complex logarithm restricted to the open right half-plane. The
bundled transform formulas in
[`Gaussian/Fourier.lean`](../MeyerProblem/Gaussian/Fourier.lean) are

```text
Fourier(g_z)     = w^(-1/2) * g_z'
Fourier(g_z^odd) = -i * w^(-3/2) * g_z'^odd.
```

The explicit `-i` in the second formula is the sign that ultimately selects the odd `.negI`
sector. `MeyerProblem.rightHalfPower`, `LogR`, and their algebraic laws live in
[`RightHalfPlanePower.lean`](../MeyerProblem/Analytic/RightHalfPlanePower.lean).

## Shifted roots and q-series

The support radii are `r_n = sqrt(n + theta)`. A shifted q-series is defined directly by

```text
sum_n a_n * exp(2 * pi * i * (n + theta) * z),
```

rather than by a formal fractional power of `q`. This is
`MeyerProblem.ShiftedQSeries.sum` in
[`Series/ShiftedQSeries.lean`](../MeyerProblem/Series/ShiftedQSeries.lean). Pairing an even atomic
datum with `g_z` gives twice this series. Pairing an odd datum with `g_z^odd` gives twice the
series after multiplying its positive coefficients by `r_n`; see
`MeyerProblem.evenAtomic_gaussian_pairing` and
`MeyerProblem.oddAtomic_oddGaussian_pairing` in
[`MeasureSeriesCorrespondence.lean`](../MeyerProblem/Series/MeasureSeriesCorrespondence.lean).

## Eta logarithm and real powers

On the upper half-plane, the selected eta logarithm is the product-normalized branch

```text
logEta(z) = pi * i * z / 12
          + sum_n log(1 - exp(2 * pi * i * (n + 1) * z)).
```

Here every `log` is mathlib's principal complex logarithm; the product factors stay in its slit
plane. `MeyerProblem.Eta.exp_logEta` proves that exponentiation recovers mathlib's Dedekind eta.
The exact additive laws, with no equality modulo `2*pi*i*Z`, are:

```text
logEta(z + 1) = logEta(z) + pi*i/12
logEta(-1/z)  = logEta(z) + (1/2) * LogR(-i*z).
```

They are implemented by `MeyerProblem.Eta.logEta_add_one` and
`MeyerProblem.Eta.logEta_S` in [`CanonicalLog.lean`](../MeyerProblem/Eta/CanonicalLog.lean) and
[`Transformations.lean`](../MeyerProblem/Eta/Transformations.lean). Real eta powers are always

```text
etaRealPow(r,z) = exp(r * logEta(z));
```

they are never parsed as a bare complex power. See
[`RealPowers.lean`](../MeyerProblem/Eta/RealPowers.lean).

## Generalized eta product and level four

Lean writes

```text
A = 24*theta - 4*kappa
B = 10*kappa - 48*theta
Phi_(kappa,theta)(z) = eta(z)^A * eta(2z)^B * eta(4z)^A,
```

using `etaRealPow` for all three powers. The level-four involution is
`W4(z) = -1/(4z)`. The exact translation and Fricke laws are
`MeyerProblem.Eta.generalizedEtaProduct_vadd_one` and
`MeyerProblem.Eta.generalizedEtaProduct_frickeFour` in
[`GeneralizedProduct.lean`](../MeyerProblem/Eta/GeneralizedProduct.lean).

A strict additive denominator-logarithm cocycle on the `SL(2,Z)` lift of `Gamma_0(4)` cannot
exist: the central element `-1` fixes the upper half-plane and squares to the identity while its
denominator is `-1`. `MeyerProblem.Modular.no_strict_gamma0Four_log_cocycle` formalizes this
obstruction. Coherent composition and inversion therefore use witness-level
`MeyerProblem.Modular.RealWeightAutomorphyData`, whose logarithm and unitary multiplier travel
together; see [`RealWeightAutomorphy.lean`](../MeyerProblem/Modular/RealWeightAutomorphy.lean).

## Regression points

The canonical test target checks the convention-sensitive declarations through modules under
`MeyerProblem/Checks/`. In particular, changes to Fourier transforms, eta branches, cusp
constants, or classification endpoints must preserve:

- Fourier square and fourth power;
- even factor `w^(-1/2)` and odd factor `-i*w^(-3/2)`;
- generator coefficient zero equal to `1`;
- the corrected cusp-`1/2` constant norm `2^(-1/2)`; and
- inclusive thresholds `theta = 1/8` and `theta = 3/8`.
