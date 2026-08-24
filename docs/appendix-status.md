# Optional theta-group appendix status

The principal shifted square-root classification is proved through the `MeyerProblem` target by
the quotient-rigidity route.  It neither imports nor relies on the optional theta-group appendix.
The appendix has separate public and regression roots:

```sh
lake build MeyerProblemAppendix MeyerProblemAppendixTests
```

The contour proof uses Lean `4.34.0-rc1`, mathlib commit
`4fae4090fac768a5f28c40290d3b3b80a1365c1a`, and Tau Ceti commit
`36f8a7047e634cf083429450d7686be0daae7114`, exactly as pinned by the project manifest.

## What is formalized

`MeyerProblem.Appendix.ThetaGroup` defines the concrete subgroup
`ThetaGroup = closure {S, T^2}`, proves the exact `S^2 = -I` relation and projective action,
derives the rescaled translation and inversion laws, and establishes elementary boundary facts for
the classical closed theta region.

`MeyerProblem.Appendix.ThetaGeometry` proves a three-state left/right coset normal form, exhaustive
and disjoint cusp classes represented by `infinity` and `1`, and a direct reduction theorem showing
that every theta-group orbit meets the closed region `|Re z| <= 1`, `|z| >= 1`. It evaluates the
genuine iterated hyperbolic-density integral over that region as `pi`.

`MeyerProblem.Appendix.ThetaFundamentalDomain` proves projective uniqueness in the strict region:
only `I` and `-I` can carry one strict-region point to another. It derives disjointness of all
noncentral translates and transports invariant upper-half-plane volume exactly to the planar
`dx dy / y^2` integral and its Tonelli fibre form.

`MeyerProblem.Appendix.ThetaOrbifold` proves the literal projective presentation by ping-pong:
the faithful theta action is `C₂ * ℤ`, its reduced alternating word is unique, and the integral
action kernel is exactly `{±I}`. It classifies the stabilizer of `i` as the order-two projective
inversion group, proves strict-region stabilizers are trivial, and derives the exact orbifold
weight `1/2`.

`MeyerProblem.Appendix.AreaNormalization` completes that measure-theoretic calculation: exceptional
endpoint fibres are removed only through their outer measure zero, the interior fibre integral is
evaluated, and the transported invariant volume is proved exactly equal to `ENNReal.ofReal pi`.

`MeyerProblem.Appendix.CuspOne` reconciles the repository and paper scaling matrices, proves the
branch-exact cusp-one multiplier, derives a polynomial strip bound, and uses a periodic twist plus
removable-singularity theory to construct the holomorphic q-expansion. It exposes a nonnegative
real cusp-one order with an exact leading-index formula.

`MeyerProblem.Appendix.Valence` proves Petersson-norm invariance under every element of the
concrete theta group, the forced zero at `i` for negative sign, and all arithmetic, coefficient
cancellation, and dimension consequences of the exact valence equality.

`MeyerProblem.Appendix.GreenValence` supplies the local analytic side of the valence calculation:
an analytic complex extension, finite interior zero orders and divisors, the orbifold half-order at
`i`, harmonicity away from zeros, exact Euclidean and hyperbolic Laplacian formulas for the
Petersson logarithm, Jensen's disk formula, and compact truncated-domain/finite-zero
infrastructure. `Checks.AppendixAgreement` proves that the appendix's threshold and negative-sign
finrank conclusions select the same branches as the principal classification.

`MeyerProblem.Appendix.GlobalValence` constructs the exact width-two expansion and order at
infinity, genuine finite nonnegative divisor masses on compact theta truncations, and the exact
curvature mass `kappa * pi / 2`. `MeyerProblem.Appendix.CuspBoundary` proves normalized
leading-factor and logarithmic-remainder limits at both cusps, the resulting boundary decay
coefficients, and exact `T^2`/`S` Petersson-log side pairings.

`MeyerProblem.Appendix.GlobalDivisor` proves uniform zero-free neighborhoods at both cusps for a
nonzero form. Consequently all strict-domain zeros lie in one compact truncation and the genuine
strict-interior zero set is finite, rather than merely finite on each separately chosen truncation.

`MeyerProblem.Appendix.CompactifiedThetaDivisor` descends analytic zero order through the literal
projective theta action, defines distinct infinity and cusp-one compactification points, and
identifies their coefficients together with the elliptic half-order. It also proves uniqueness and
finiteness for strict-region zero-orbit representatives and defines their finite orbit mass. Its
global orbit set deduplicates the paired closed-boundary representatives and defines the genuine
nonelliptic mass `thetaOtherInteriorOrbitMass` used by the final formula.

`MeyerProblem.Appendix.GreenStokesBridge` proves exact local and finite-family logarithmic residues,
vertical-side cancellation, the width-two q-parameter pullback, and the infinity horizontal
contribution. `MeyerProblem.Appendix.DistributionalLaplacian` constructs genuine locally integrable
logarithmic and Petersson distributions, their weak Laplacian actions, the curvature distribution,
and the finite `2*pi*order*delta` mass side of the local Poincare--Lelong formula.

## Global contour and argument principle

The global step is formalized with Tau Ceti's generalized contour argument
principle, pinned alongside Lean and mathlib. The proof is split into auditable lower-level layers:

- `RectangleArgumentPrinciple`, `AnalyticFactorization`, and `ThetaArgumentPrinciple` provide the
  rectangle, half-disc, finite-zero, and logarithmic-derivative primitives;
- `UnitArc` and `CuspContour` evaluate the inversion-paired unit arc and the cusp-one local
  q-parameter pieces;
- `ThetaBoundary` constructs the actual six-piece contour (right side, ceiling, left side, left
  cusp horocycle, clockwise unit arc, right cusp horocycle), proves continuity, closedness,
  piecewise-C1 immersion and upper-half-plane containment, and contracts it inside a
  zero-confining open neighbourhood;
- `ThetaWinding` proves the exterior, strict-interior, unit-arc, and elliptic generalized winding
  weights, while `ThetaHalfWeights` proves the two vertical-side half-weights by slit-plane
  logarithmic telescoping; `1`, `0`, and `1/2` occur in the expected cases;
- `ThetaOrbitMass` passes from the finite closed-domain zero set to projective theta orbits. A
  nonelliptic orbit is either represented once in the strict region or twice on paired boundary
  pieces, while the elliptic orbit at `i` is represented once with half weight;
- `ThetaPVAssembly` uses one synchronized spatial excision for translated vertical sides and
  inversion-paired arc points. The vertical terms cancel, the ceiling reads the infinity order,
  and the cusp pieces plus unit arc read the cusp-one order and `pi*i*kappa/2` curvature term;
- `ThetaValenceFormula` compares that geometric principal value with Tau Ceti's
  boundary-tolerant logarithmic-derivative argument principle and divides by `2*pi*i`.

This derives the exact theta valence equality, discharges both valence-certificate predicates, and
makes the negative-sign vanishing and at-most-one-dimensionality conclusions unconditional. The
appendix imports neither the principal `Classification` chain nor `Modular.Rigidity`; conversely,
the principal `MeyerProblem` root still imports no appendix module.

The public completion boundary is:

- `thetaValenceFormula` for the equality between the two cusp orders, the elliptic half-order,
  every other projective interior-orbit order, and `kappa / 4`;
- `hasThetaValenceEquality` and `hasNegativeThetaValenceEquality` for the two previously
  certificate-shaped propositions;
- `negativeAutomorphicSeries_eq_zero` and
  `finrank_negativeAutomorphicSeries_eq_zero` for the negative-sign space; and
- `finrank_automorphicSeries_le_one` for the fixed-sign dimension bound.
