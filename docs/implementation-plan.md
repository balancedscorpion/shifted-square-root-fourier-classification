# Lean formalisation implementation plan

## 1. Objective and completion standard

The objective is a complete, reproducible, no-placeholder Lean 4 formalisation of the shifted
square-root classification in the authors' manuscript *Crystalline Measures on Shifted Square-Root
Sets*, including the measure-facing theorem stated there. The manuscript was supplied privately for
formalisation and is intentionally not included in this public repository. The implementation
follows `LEAN_FORMALISATION_ROADMAP.md`, while this document records the execution order, file and
theorem boundaries, and evidence required to advance each gate.

The project is complete only when all of the following are simultaneously true:

1. A clean checkout selects the pinned Lean toolchain and exact mathlib commit without relying on machine-global configuration.
2. `./scripts/check.sh` succeeds locally and checks every production Lean module.
3. Production modules contain no `sorry`, `admit`, `axiom`, `unsafe`, or hidden placeholder declarations introduced by this project.
4. Every theorem named in the completion matrix below is implemented and reachable from its designated principal or appendix public root.
5. The public classification includes all four Fourier sectors, the endpoints `θ = 1/8` and `θ = 3/8`, the total dimension formula, explicit nonzero generators, and the odd eigenvalue `-i` under the pinned Fourier convention.
6. The coefficient/distribution model is connected to a locally finite atomic Radon interface matching the statement of the paper.
7. The local hook checks each candidate commit, the pull-request workflow verifies the proposed
   merge before it is accepted, and the push-to-`main` workflow records a successful run for the
   merged commit.
8. The roadmap's independent theta-group valence appendix is implemented after the principal classification, unless the user explicitly removes that optional second phase from scope.
9. A final requirement-by-requirement audit identifies direct evidence for every roadmap exit criterion and definition-of-done item.

Passing a subset of modules, replacing a theorem with a weaker formulation, or documenting an unproved mathematical step does not satisfy completion.

## 2. Reproducible baseline

The current pinned baseline, upgraded to consume Tau Ceti's generalized contour argument
principle for the independent appendix, is:

- Lean: `leanprover/lean4:v4.34.0-rc1`;
- mathlib: commit `4fae4090fac768a5f28c40290d3b3b80a1365c1a`;
- Tau Ceti: commit `36f8a7047e634cf083429450d7686be0daae7114`;
- Lake manifest: committed after `lake update` resolves the transitive package graph.

The baseline may be changed only in a dedicated dependency update after the full local check passes before and after the change. The roadmap's dated API audit must be revalidated against this exact commit while implementing each module.

## 3. Verification discipline

### 3.1 Canonical commands

The repository will provide these commands:

```text
./scripts/check.sh
lake build
lake env lean MeyerProblem/Path/To/ChangedModule.lean
```

`./scripts/check.sh` is authoritative. It must:

1. validate formatting and repository invariants;
2. reject forbidden declarations in production `.lean` files;
3. run `lake build` from the project root;
4. run all executable regression checks or test targets; and
5. fail on the first unsuccessful command.

The release version must also inspect the compiled Lean environment and report the axioms used by every public project theorem. A text scan catches obvious placeholders early; it is not accepted as the sole no-placeholder proof because generated declarations can depend on `sorryAx` without containing the source token.

For every edited Lean module, run the targeted `lake env lean …` command before running the whole project check. Record the latest successful full check in `docs/verification-log.md` with the commit or worktree identifier, toolchain, mathlib commit, command, and outcome.

### 3.2 Placeholder policy

There are no temporary placeholders in production modules. Exploratory files must live under `Spikes/`, must not be imported by `MeyerProblem.lean`, and must be removed or converted to checked proofs before their gate can close. The canonical check scans only Lean source, so illustrative `sorry` text in Markdown does not cause false failures.

### 3.3 Proof regression policy

Each convention-sensitive result gets a named theorem, not merely a successful simplifier call:

- Fourier square and fourth power;
- reflection/parity correspondence;
- even Gaussian constant;
- odd Gaussian sign;
- `T`, `S`, `W₄`, and `U` transformations;
- `|C₃| = 2⁻¹/²` at cusp `1/2`;
- coefficient zero of each generator;
- both classification endpoints.

## 4. Dependency and promotion model

Work moves through gates in this strict order:

```text
G0 bootstrap and verification
  -> R0 high-risk API and feasibility probes
  -> G1 shifted-root geometry and polynomial growth
  -> G2 atomic tempered distributions and growth equivalence
  -> G3 Fourier ambient space, sectors, projectors, and parity
  -> G4 bundled Gaussians, transforms, and parameter regularity
  -> G5 Gaussian totality
  -> G6 shifted holomorphic series and measure-series equivalence
  -> G7 eta logarithm, transformations, and real powers
  -> G8 generalized eta product and projective Γ₀(4) automorphy
  -> G9 cusp package and polynomial coefficient bound
  -> G10 weight-zero quotient rigidity
  -> G11 explicit generators and complete sector classification
  -> G12 locally finite atomic Radon interface
  -> G13 principal-theorem release audit
  -> G14 independent theta-group valence appendix
  -> G15 full-roadmap completion audit
```

A gate closes only after its public files build together, its regression theorems compile, the full local check passes, and its evidence is entered in the verification log. Downstream APIs may be sketched in documentation, but downstream production modules do not import unfinished spike files.

## 5. Phase 0 — project, tooling, and governance (`G0`)

### Artifacts

- `lean-toolchain` with the exact Lean release.
- `lakefile.toml` with mathlib pinned to the exact commit.
- committed `lake-manifest.json`.
- `.gitignore` for `.lake` and generated build artifacts.
- `MeyerProblem.lean` as the stable public import root.
- `MeyerProblem/Basic.lean` containing the namespace and only genuinely global notation/helpers.
- `scripts/check.sh`, `.githooks/pre-commit`, and `scripts/install-hooks.sh`.
- `.github/workflows/lean.yml` running the canonical check on pull requests targeting `main`, on
  pushes to `main`, and by manual dispatch, so both the proposed merge and merged commit are checked.
- `.github/pull_request_template.md` containing local-check and owner-sign-off fields.
- `docs/verification-log.md`.
- compile-only API probes for distributions/Fourier, eta/E₂, modular-form cusp predicates, and measure construction.

### Work

1. Install/select the pinned toolchain through Elan.
2. Resolve dependencies with `lake update` and obtain mathlib's binary cache where available.
3. Build an empty public library locally.
4. Implement a production-source placeholder scan using explicit paths and extensions.
5. Make the pre-commit hook invoke exactly the same script as CI.
6. Configure the workflow for pull requests targeting protected `main`, pushes to `main`, and
   manual dispatch. Use the pull-request run to verify the proposed merge and the push run as the
   durable merged-commit record; keep recorded owner sign-off as a separate governance gate.
7. Document that GitHub cannot count an author's review of their own pull request; represent owner self-approval with an explicit owner sign-off field and manual merge action.
8. Add an environment-level axiom audit target before calling the project release-ready.

### Gate evidence

- Clean `lake update` and `lake build` succeed.
- `./scripts/check.sh` succeeds.
- A controlled temporary forbidden token makes the check fail, and removal restores success.
- The hook is installed and invokes the canonical script.
- Workflow syntax is valid and its triggers are a pull request targeting `main`, a push to `main`,
  and manual dispatch.

## 5A. Risk-closure probes (`R0`, run in parallel with early foundations)

Before building large downstream APIs, compile bounded probes for the five highest-risk bridges:

1. Gaussian totality in the Schwartz topology, including the exact density theorem that will close the proof.
2. Eta inversion via `logDeriv_eta_eq_E2` and the E₂ slash transformation from `EisensteinSeries/E2/Transform.lean`.
3. A constructive `T,U` reduction for projective `Γ₀(4)` and the sign convention for canonical lifts.
4. Reduction of mathlib's every-cusp `ModularForm` boundedness predicate to the three concrete cusp representatives.
5. A shifted-root-specific locally finite Radon representation whose action agrees with the atomic distribution.

Each probe records exact imports, theorem names, and remaining lemmas in a decision document. A probe may contain unfinished experiments under `Spikes/`, but no dependent production gate closes until the relevant risk theorem exists without placeholders.

The production decisions and compiled evidence are recorded in
[`gaussian-totality-decision.md`](gaussian-totality-decision.md),
[`eta-inversion-decision.md`](eta-inversion-decision.md),
[`gamma0-four-decision.md`](gamma0-four-decision.md),
[`cusp-reduction-decision.md`](cusp-reduction-decision.md), and
[`radon-representation-decision.md`](radon-representation-decision.md).

## 6. Phase 1 — shifted roots and reusable polynomial growth (`G1`)

### Modules

- `MeyerProblem/PolynomialGrowth.lean`
- `MeyerProblem/Atomic/ShiftedRoots.lean`
- `MeyerProblem/Atomic/ShiftedGrowth.lean`

### Definitions

- `MeyerProblem.PolynomialGrowth` for complex-valued sequences, represented in a form stable under algebraic operations and comparison with `Filter.IsBigO`.
- `shiftedRadius (θ : ℝ) (n : ℕ) = sqrt (n + θ)`.
- positive, negative, and symmetric shifted-root sets.
- an explicit point-isolation radius.

### Required theorem groups

1. Polynomial growth: zero/one/constant, addition, subtraction, scalar multiplication, norm domination, products, finite modification, monotonic exponent enlargement, multiplication and division by `shiftedRadius` under `0 < θ`.
2. Radius identities: positivity, nonzero, square identity, strict monotonicity, injectivity, successor gap identity, comparison with `sqrt (n+1)`.
3. Set geometry: positive/negative disjointness, symmetry, injective parametrisations, finite intersection with compact/bounded sets.
4. Quantitative separation: a concrete lower gap bound and a support-isolating interval/bump radius with explicit polynomial dependence.

### Tests

- Instantiate basic lemmas at `θ = 1/8`, `1/4`, and `3/8`.
- Prove sample summability estimates for polynomial weights against powers `(1+n)⁻ᵏ`.
- Targeted build of both modules followed by the full check.

## 7. Phase 2 — atomic tempered distributions (`G2`)

### Modules

- `MeyerProblem/Atomic/Data.lean`
- `MeyerProblem/Atomic/LocalAction.lean`
- `MeyerProblem/Atomic/Bump.lean`
- `MeyerProblem/Atomic/TemperedDistribution.lean`
- `MeyerProblem/Atomic/Support.lean`
- `MeyerProblem/Atomic/TemperedGrowth.lean`

### Architecture

Separate unrestricted `RawShiftedAtomicData` from polynomial-growth `ShiftedAtomicData`. Raw data acts by a finite sum on compactly supported tests. Define raw temperedness as the existence of a tempered distribution agreeing with that local action; do not write an infinite Schwartz sum for arbitrary coefficients before proving summability. Use a coefficient submodule or bundled subtype whose polynomial-growth data are `pos neg : ℕ → ℂ`. Provide an extensionality theorem based only on coefficients and explicit module instances. Define parity-specific coefficient modules after the general module.

The canonical map to `TemperedDistribution ℝ ℂ` is a linear map in the coefficients.  Each value
is, by definition and proof, a continuous linear functional on Schwartz space; its value on a
Schwartz function is the sum of positive and negative atom pairings, and absolute summability is
proved before the distribution is bundled.  Do **not** give the coefficient space its inherited
pointwise topology and claim that this outer linear map is continuous: finite-support spikes moving
to infinity converge pointwise to zero while their amplitudes can be chosen so a fixed Schwartz
pairing remains one.  An outer continuous-linear-map API would require a separately designed
weighted LF/inductive-limit topology, which the classification theorem does not need.

### Required theorem groups

1. Arbitrary Schwartz decay dominates polynomial coefficient growth along `shiftedRadius`.
2. Absolute and unconditional convergence of positive, negative, even, and odd atom sums.
3. A uniform Schwartz seminorm bound proving continuity of the functional.
4. Linearity, evaluation formula, reflection formula, and compatibility with even/odd constructors.
5. Distributional support containment in `shiftedRootSet θ`.
6. In `Atomic/Bump.lean`, a fixed compactly supported smooth bump, translated and scaled by the isolation radius, together with quantitative iterated-derivative and Schwartz-seminorm estimates.
7. Coefficient recovery from bump pairings and injectivity of the canonical map.
8. Reverse growth: every tempered atomic functional on the fixed shifted-root container has polynomially growing coefficients.
9. A two-way growth-equivalence theorem matching Proposition 2.4 of the paper.

### Gate evidence

- The coefficient-to-distribution map is an injective linear map.
- General, even, and odd evaluation formulas are `[simp]`-usable without unfolding topology internals.
- Both directions of the growth equivalence compile without measure assumptions.
- The full check passes.

## 8. Phase 3 — Fourier ambient space and sector decomposition (`G3`)

### Modules

- `MeyerProblem/FourierNormalization.lean`
- `MeyerProblem/LinearAlgebra/FourierOrderFour.lean`
- `MeyerProblem/Atomic/SectorCoefficients.lean`
- `MeyerProblem/Atomic/Sectors.lean`

### Architecture decision

Define the admissible ambient space as a submodule of pairs `(physical, spectral)` satisfying

```text
𝓕 (atomicToTD physical) = atomicToTD spectral.
```

Fourier acts constructively by `(physical, spectral) ↦ (spectral, reflect physical)`. Injectivity of `atomicToTD` makes the physical projection injective and proves this pair model is equivalent to the intended range/intersection definition. Do not use a structure with an arbitrary chosen duplicate witness, and do not define sectors on all atomic data before proving Fourier closure.

### Required theorem groups

1. Exact mathlib/paper Fourier convention bridge.
2. `𝓕² = reflection` and `𝓕⁴ = id` on complex tempered distributions.
3. Fourier invariance of `MeyerSpace`.
4. A finite type of the four eigenvalues with values `1`, `-1`, `i`, `-i` and exhaustive algebraic identities.
5. The four projectors, idempotence, orthogonality, sum-to-identity, and range characterisation.
6. Internal direct-sum decomposition of `MeyerSpace`, with no finite-dimensionality hypothesis.
7. Parity from Fourier square, and linear equivalences from even/odd coefficient modules to the appropriate sectors.
8. A convention regression proving the eventual odd positive-sign Fricke law corresponds to Fourier eigenvalue `-i`.

### Gate evidence

- A theorem directly corresponding to Proposition 2.2 of the paper.
- The ambient-space definition is used by the total-dimension API; sectors are not accidentally submodules of all atomic data without an admissibility condition.
- Full local check passes.

## 9. Phase 4 — bundled complex Gaussians (`G4`)

### Modules

- `MeyerProblem/Gaussian/Schwartz.lean`
- `MeyerProblem/Gaussian/Fourier.lean`
- `MeyerProblem/Gaussian/ParameterHolomorphy.lean`
- `MeyerProblem/Analytic/RightHalfPlanePower.lean`

### Work

1. Prove a reusable one-dimensional polynomial-times-decaying-Gaussian Schwartz criterion.
2. Bundle `g_z(x) = exp(2πizx²)` and `x g_z(x)` for `z` in the upper half-plane.
3. Define the right-half-plane logarithm/power used in Gaussian factors.
4. Lift mathlib's function-level Gaussian transform to equality of bundled Schwartz maps.
5. Prove the exact even and odd Fourier formulas, including branches and constants.
6. Establish local uniform seminorm bounds in the parameter.
7. Prove scalar pairing holomorphy for every tempered distribution; implement full Schwartz-space-valued holomorphy only if it reduces, rather than expands, the dependency surface.

### Regression tests

- Specialise to a positive imaginary parameter and recover the real Gaussian formula.
- Check the two Fourier formulas under a second Fourier application.
- Isolate the odd sign as a named theorem.

## 10. Phase 5 — totality of scaled Gaussians (`G5`)

### Modules

- `MeyerProblem/Gaussian/Hermite.lean` if the Hermite route is selected.
- `MeyerProblem/Gaussian/Totality.lean`
- temporary `Spikes/GaussianTotality*.lean`, removed before closing the gate.

### Decision spike

Begin these prototypes during `R0`, then finish the selected proof here before committing the public correspondence:

1. Hermite route: formalise polynomial-Gaussian derivatives and determine the exact theorem needed for density of Hermite functions in Schwartz space.
2. Transform route: test whether even/odd tempered distributions can be reduced to uniqueness of a Laplace transform under `x ↦ x²` without introducing a larger pushforward/distribution theory.

Record the decision and evidence in `docs/gaussian-totality-decision.md`. The public API remains:

- an even tempered distribution annihilating every positive-scale even Gaussian is zero;
- an odd tempered distribution annihilating every positive-scale odd Gaussian is zero.

### Gate evidence

- Both annihilator theorems are proved.
- The proof covers the topology of Schwartz space, not merely pointwise or `L²` density.
- All spike files are absent from production imports and the full check passes.

## 11. Phase 6 — shifted series and measure-series equivalence (`G6`)

### Modules

- `MeyerProblem/Series/ShiftedQSeries.lean`
- `MeyerProblem/Series/AutomorphicSeries.lean`
- `MeyerProblem/Series/BoundaryGrowth.lean`
- `MeyerProblem/Series/MeasureSeriesCorrespondence.lean`
- `MeyerProblem/Series/MeasureSeriesEquivalence.lean`

### Required theorem groups

1. Normal convergence and holomorphy of shifted q-series with polynomial coefficients.
2. Termwise differentiation, coefficient uniqueness, and boundary growth.
3. A vector-space/submodule API for `A^ε_{κ,θ}` with exact `T` and `W₄` laws.
4. Even pairing identity and linear equivalences for Fourier eigenvalues `±1` at weight `1/2`.
5. Odd pairing identity, coefficient multiplication/division by `r_n`, and linear equivalences for eigenvalues `±i` at weight `3/2`.
6. Inverse proofs using Gaussian totality.

### Gate evidence

- Four actual linear equivalences, not one-way maps.
- Explicit theorem `i * (-i) = 1` is connected to the odd correspondence.
- Coefficient and function extensionality theorems compile.

## 12. Phase 7 — eta logarithm and real powers (`G7`)

### Modules

- `MeyerProblem/Eta/CanonicalLog.lean`
- `MeyerProblem/Eta/Transformations.lean`
- `MeyerProblem/Eta/RealPowers.lean`

### Work

1. Define the explicit normally convergent logarithmic eta product on the upper half-plane.
2. Prove holomorphy, exponential equality with mathlib's eta, nonvanishing, normalization on the imaginary axis, and uniqueness.
3. Prove exact additive `T` and `S` laws with no equality modulo `2πiℤ`, using the E₂/log-derivative route as the first implementation path and evaluating the constant at `i`.
4. Define real eta powers via this logarithm.
5. Prove their algebra, holomorphy, nonvanishing, q-product, and exact transformation laws.

### Gate evidence

- Evaluation at `i` pins the inversion constant.
- Negative and fractional real exponents are exercised in regression examples.
- No use of unconstrained `Complex.cpow` remains in transformation statements.

## 13. Phase 8 — generalized eta product and level-4 automorphy (`G8`)

### Modules

- `MeyerProblem/Eta/GeneralizedProduct.lean`
- `MeyerProblem/Eta/QExpansion.lean`
- `MeyerProblem/Series/EtaProductSeries.lean`
- `MeyerProblem/Modular/Matrices.lean`
- `MeyerProblem/Modular/Gamma0Four.lean`
- `MeyerProblem/Modular/RealWeightAutomorphy.lean`

### Required theorem groups

1. Arithmetic identities for exponents `A` and `B`.
2. Holomorphy, nonvanishing, q-product, leading exponent, and coefficient zero of `Φ_{κ,θ}`.
3. Exact `T` and `W₄` laws and `W₄²` consistency.
4. Concrete matrices/actions for `T`, `U`, `σ`, and `W₄`.
5. Projective generation/invariant-function induction for `Γ₀(4)` using `T` and `U`.
6. A branch-controlled logarithmic automorphy witness and unitary multiplier, with a formal no-go
   theorem for the impossible strict `SL(2, ℤ)` logarithmic cocycle and named witness composition/
   inversion laws.
7. Full projective real-weight automorphy and exact weight-zero cancellation for quotients.

### Gate evidence

- A function invariant under `T` and `U` is theoremically invariant under `Γ₀(4)`.
- `Φ` has full automorphy, not only generator equations.
- Coefficients exist as a named unique sequence with `c₀ = 1`.

## 14. Phase 9 — cusps and coefficient growth (`G9`)

### Modules

- `MeyerProblem/Eta/CuspConstants.lean`
- `MeyerProblem/Modular/CuspClassification.lean`
- `MeyerProblem/Modular/Cusps.lean`
- `MeyerProblem/Modular/CuspHalf.lean`
- `MeyerProblem/Modular/CuspHalfExpansion.lean`
- `MeyerProblem/Modular/EtaCoefficientGrowth.lean`
- `MeyerProblem/Series/EtaProductExistence.lean`

### Required theorem groups

1. Representatives and widths of the three cusps `∞`, `0`, and `1/2`.
2. Fricke transfer between infinity and zero.
3. Exact identities under `σ` at the eta-log level, together with bridges between the disk, right-half-plane, and upper-half-plane logarithms. Use the selected constants `C₁ = exp(-πi/6)`, `C₂ = exp(-πi/12)`, and `C₃ = exp(-log(2)/2 - πi/12)` under the paper's branches.
4. Exact theorem `‖C₃‖ = 2⁻¹/²` after those logarithms have been fixed.
5. Cusp-`1/2` factorisation with order `s = κ/2 - 2θ` and a zero-free normalized disk factor.
6. Uniform upper and lower asymptotics at the cusp.
7. Finite-index/fundamental-domain growth estimate for real weight.
8. A reduction theorem showing that every cusp/scaling matrix in mathlib's modular-form predicate is equivalent to one of the three concrete representatives, with boundedness transported through the relevant group element, translation, and positive scaling.
9. Horizontal-line Fourier inversion and polynomial coefficient bounds.
10. Membership of `Φ` in the positive automorphic-series space when `s ≥ 0`.

### Gate evidence

- The three normalized orders are exactly `θ`, `θ`, and `κ/2 - 2θ`.
- Endpoint `s = 0` is explicitly tested.
- `phiCoeff` has polynomial growth under precisely `θ ≤ κ/4`.

## 15. Phase 10 — quotient rigidity (`G10`)

### Modules

- `MeyerProblem/Modular/WeightZeroQuotient.lean`
- `MeyerProblem/Modular/WeightZeroCusps.lean`
- `MeyerProblem/Modular/WeightZeroHalfCusp.lean`
- `MeyerProblem/Modular/Rigidity.lean`

### Work

1. Define `R = f / Φ` and prove upper-half-plane holomorphy.
2. Prove `T`, `W₄`, `U`, and full `Γ₀(4)` laws after weight/multiplier cancellation.
3. Prove boundedness/holomorphy at infinity and zero.
4. At `1/2`, prove periodicity and eliminate negative Fourier/Laurent modes using `s < 1`; when `s < 0`, prove the cusp value vanishes.
5. Bundle `R` as a standard mathlib modular form of weight zero for `Γ₀(4)`.
6. Apply `ModularForm.eq_const_of_weight_zero` and classify the constant for both signs and all `s`.

### Gate evidence

- Generalized rigidity is proved for all `0 < κ < 2`.
- Positive sign is a one-dimensional span exactly when `θ ≤ κ/4`; negative sign is zero.
- The proof imports no optional valence appendix.

## 16. Phase 11 — generators and main classification (`G11`)

### Modules

- `MeyerProblem/Classification/Generators.lean`
- `MeyerProblem/Classification/SectorTransfer.lean`
- `MeyerProblem/Classification/Thresholds.lean`
- `MeyerProblem/Classification/Main.lean`
- `MeyerProblem/Classification/Coordinates.lean`

### Required theorem groups

1. Even generator from `phiCoeff (1/2) θ`, polynomial growth, nonzero coefficient, and Fourier eigenvalue `+1` for `θ ≤ 1/8`.
2. Odd generator from `phiCoeff (3/2) θ / r_n`, polynomial growth, nonzero coefficient, and Fourier eigenvalue `-i` for `θ ≤ 3/8`.
3. `eq_span` and `eq_bot` theorems for all four sectors.
4. Finite-dimensional instances and exact `finrank` formulas.
5. An internal direct-sum equivalence and total-space dimension formula.
6. A unique decomposition of every admissible datum into the surviving generators.
7. Concrete endpoint theorems at `1/8` and `3/8`.

### Gate evidence

- Public theorem matches Theorem 1.1 of the paper under `0 < θ < 1`.
- Tests distinguish the three parameter ranges and both inclusive endpoints.
- The public odd sector is `-i`; the `+i` sector is zero.

## 17. Phase 12 — locally finite atomic Radon interface (`G12`)

### Module

- `MeyerProblem/Atomic/Radon.lean`
- `MeyerProblem/Atomic/RadonTempered.lean`
- `MeyerProblem/Classification/Radon.lean`

**Current status (20 August 2026): complete locally.** The base wrapper supplies compact-test
integration, exact singleton masses, support, regular total variation, and local finiteness. The
polynomial-growth submodule supplies arbitrary-Schwartz integration and a canonical tempered
distribution. `RadonMeyerSpace.linearEquivMeyerSpace` identifies measure-facing admissible
physical/spectral pairs with the coefficient space, and `temperedAtomicRadonClassification`
transfers the full classification to that public measure language.

### Work

1. Define a shifted-root-specific locally finite complex atomic Radon object without falsely using globally finite `ComplexMeasure` for an infinite Dirac comb; generalize only after the fixed-container theorem works.
2. Tie the support field extensionally to the nonzero coefficient locus, avoiding arbitrary zero-coefficient support noise.
3. Define integration against compactly supported continuous functions and prove finiteness/locality.
4. Define local total variation and prove local finiteness/regularity facts supporting the word “Radon”.
5. Under polynomial growth, define the action on Schwartz functions and prove equality with the canonical tempered distribution.
6. Prove unique coefficient extraction for objects supported in `Λθ`.
7. Transfer the distribution classification to the measure-facing statement.

### Gate evidence

- Infinite global total variation is allowed.
- The public theorem is stated in measure language and is definitionally connected to the proven coefficient theorem.
- Uniqueness, support containment, local finiteness, and temperedness are all theorem-level facts.

## 18. Phase 13 — principal-theorem release audit (`G13`)

### Work

1. Ensure `MeyerProblem.lean` imports exactly the stable public theorem chain.
2. Generate or maintain `docs/proof-dependency-map.md` mapping paper labels to Lean declarations.
3. Add module docs and docstrings for public declarations.
4. Run targeted endpoint, sign, nonzero-generator, and cusp-constant regressions.
5. Run `./scripts/check.sh` from a clean checkout using the committed manifest and cache procedure.
6. Push the exact locally verified candidate to a pull request, require its exact-head workflow to
   pass, record owner approval, merge it, and require the resulting `main` workflow to pass as the
   server completion record.
7. Audit every required main-proof line of the roadmap definition of done against files, declarations, and command output.
8. Record the final evidence in `docs/verification-log.md`.

## 18A. Phase 14 — independent theta-group valence proof (`G14`)

This phase implements the roadmap's optional second proof after the principal theorem is already complete. It must never replace evidence for the quotient-rigidity route.

**Current status (20 August 2026): mathematically complete on the current branch; final release
evidence remains to be recorded.** The separate appendix targets formalize the generated subgroup,
its literal projective `C₂ * ℤ` presentation and
unique reduced words, finite coset normal forms, both cusp classes, closed
region orbit coverage, strict-region projective uniqueness, invariant-volume transport, the
two-dimensional real area integral, the exact invariant-volume identity `volume = ENNReal.ofReal π`,
both cusp expansions and boundary asymptotics,
Petersson-norm invariance, finite interior divisors, exact regular Laplacians, local Jensen theory,
the exact order-two stabilizer and half-weight at `i`, fixed-point vanishing, uniform zero-free
cusp neighborhoods, finiteness of the complete
strict-interior zero set, the exact curvature budget, projective zero-order descent, two-cusp and
elliptic compactification coefficients, finite projective zero-orbit mass, exact local logarithmic
residues, the infinity q-pullback, locally integrable logarithmic distributions, the six-piece
theta contour, exact generalized winding weights, paired-boundary orbit accounting, synchronized
principal-value excisions, and the global Tau Ceti argument-principle comparison. The resulting
valence equality and its dimension/vanishing consequences are unconditional; no certificate
predicate is counted as a substitute for the analytic proof. See `appendix-status.md`.

### Modules

- `MeyerProblem/Appendix/ThetaGroup.lean`
- `MeyerProblem/Appendix/ThetaGeometry.lean`
- `MeyerProblem/Appendix/ThetaFundamentalDomain.lean`
- `MeyerProblem/Appendix/ThetaOrbifold.lean`
- `MeyerProblem/Appendix/AreaNormalization.lean`
- `MeyerProblem/Appendix/CuspOne.lean`
- `MeyerProblem/Appendix/Valence.lean`
- `MeyerProblem/Appendix/GreenValence.lean`
- `MeyerProblem/Appendix/GlobalValence.lean`
- `MeyerProblem/Appendix/CuspBoundary.lean`
- `MeyerProblem/Appendix/GlobalDivisor.lean`
- `MeyerProblem/Appendix/CompactifiedThetaDivisor.lean`
- `MeyerProblem/Appendix/GreenStokesBridge.lean`
- `MeyerProblem/Appendix/DistributionalLaplacian.lean`
- `MeyerProblem/Appendix/RectangleArgumentPrinciple.lean`
- `MeyerProblem/Appendix/AnalyticFactorization.lean`
- `MeyerProblem/Appendix/UnitArc.lean`
- `MeyerProblem/Appendix/CuspContour.lean`
- `MeyerProblem/Appendix/ThetaArgumentPrinciple.lean`
- `MeyerProblem/Appendix/ThetaBoundary.lean`
- `MeyerProblem/Appendix/ThetaWinding.lean`
- `MeyerProblem/Appendix/ThetaHalfWeights.lean`
- `MeyerProblem/Appendix/ThetaOrbitMass.lean`
- `MeyerProblem/Appendix/ThetaPVAssembly.lean`
- `MeyerProblem/Appendix/ThetaValenceFormula.lean`

### Required theorem groups

1. The theta group `Γϑ = ⟨S,T²⟩`, its projective presentation, two cusp classes, and elliptic point `i` of order two.
2. An explicit fundamental domain and area `π`.
3. Cusp-`1` scaling, quasi-period multiplier, and holomorphy derived from polynomial coefficient growth.
4. Real-weight Petersson norm invariance with unitary multiplier.
5. Distributional Laplacian of the logarithmic norm and the generalized argument principle on the
   closed six-piece theta contour.
6. Orbifold zero orders and the contribution `ordᵢ(H)/2`.
7. The theta-group valence formula and its independent consequences for thresholds, one-dimensionality, and negative-sign vanishing.

### Gate evidence

- Appendix modules build without importing or being imported by the principal classification proof.
- The six-piece contour argument uses Tau Ceti's generalized principal value and argument
  principle, with exact winding weights and paired excisions proved in project modules.
- Their upper-bound conclusions agree theoremically with the main classification.
- The full canonical check and axiom audit pass.

## 18B. Phase 15 — full-roadmap completion audit (`G15`)

Repeat the clean-checkout and local verification with both principal and appendix public targets. Audit every required and optional roadmap artifact now included in the user's full-roadmap objective, then record the exact post-merge GitHub run and declaration inventory.

## 19. Pull-request and commit sequence

The preferred review units are dependency-complete vertical slices:

1. bootstrap/tooling;
2. shifted-root geometry and polynomial growth;
3. atomic distributions and recovery;
4. Fourier normalization and sectors;
5. Gaussian Schwartz/Fourier analysis;
6. Gaussian totality;
7. shifted series and correspondence;
8. eta logarithm and real powers;
9. eta product and level-4 group layer;
10. cusps and coefficient bound;
11. rigidity;
12. generators/classification;
13. Radon interface and release audit;
14. independent theta-group valence appendix and full-roadmap audit.

Each unit must leave the branch building and the canonical local check green. If work remains on one branch, commits should still follow these boundaries so regressions can be bisected.

## 20. Risk burn-down order

The highest-risk unknowns must be attacked as soon as their prerequisites exist:

1. exact Fourier convention and bundled Gaussian constants;
2. topology required for Gaussian totality;
3. exact eta inversion with a fixed logarithm;
4. projective generation of `Γ₀(4)` and logarithmic cocycles;
5. corrected cusp-`1/2` expansion;
6. real-weight coefficient bounds;
7. bridging concrete cusp estimates into mathlib's standard `ModularForm` structure.

When a risk spike discovers missing generic infrastructure, implement the smallest reusable theorem that proves the exact roadmap statement. Do not weaken the final theorem, change the support model, drop endpoints, or substitute a numerical check.

## 21. Completion evidence matrix

| Requirement | Authoritative evidence |
|---|---|
| Reproducible project | `lean-toolchain`, `lakefile.toml`, committed manifest, clean-checkout log |
| Local verification at every step | targeted command output and `docs/verification-log.md` entries |
| No placeholders | canonical source scan plus successful full build |
| Atomic growth equivalence | declarations in `Atomic/TemperedGrowth.lean` |
| Four-sector decomposition | declarations in `Atomic/Sectors.lean` |
| Gaussian correspondence | bundled transform, totality, and equivalence declarations |
| Eta real powers | canonical-log and exact-transform declarations |
| Three cusp orders | cusp modules and explicit `C₃` norm theorem |
| Rigidity | standard weight-zero modular form and constancy theorem application |
| Exact classification | `Classification/Main.lean`, `Classification/Coordinates.lean`, and endpoint/sign regression theorems |
| Radon statement | `Atomic/Radon.lean`, `Atomic/RadonTempered.lean`, and `Classification/Radon.lean` |
| Independent valence check | `Appendix/ThetaBoundary.lean`, `Appendix/ThetaWinding.lean`, `Appendix/ThetaHalfWeights.lean`, `Appendix/ThetaOrbitMass.lean`, `Appendix/ThetaPVAssembly.lean`, `Appendix/ThetaValenceFormula.lean`, focused appendix checks, and `AppendixProjectAxioms.lean` |
| Pull-request verification | successful GitHub Actions run for the proposed merge at the current pull-request head |
| Merged-main server record | successful GitHub Actions run for the exact merged `main` SHA |

The final audit must inspect each cited declaration and log. The existence of a file or a green narrow test is not evidence for a broader requirement unless that test actually imports and checks the full public theorem chain.
