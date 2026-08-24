# Lean formalisation roadmap for the shifted square-root classification

**Source reviewed:** the authors' manuscript *Crystalline Measures on Shifted Square-Root Sets*,
supplied privately for formalisation and not included in this public repository
**Mathematical target:** the shifted square-root classification stated as Theorem 1.1 of the paper
**Proof route selected:** Gaussian correspondence + real-power eta product + weight-zero quotient rigidity on `Γ₀(4)`
**Audit date:** 20 August 2026
**Status:** the principal M0--M16 mathematics and repository-side release checks are complete. A
fresh public commit and Palomar's authoritative hosted verification remain external follow-up. The
optional theta-group appendix also derives its valence equality independently by a six-piece
contour and Tau Ceti's generalized argument principle; see `docs/appendix-status.md`.

## 1. Executive summary

The paper proves a complete classification of complex tempered atomic Radon measures supported on

\[
\Lambda_\theta=\{\pm\sqrt{n+\theta}:n\in\mathbb N_0\},\qquad 0<\theta<1,
\]

whose Fourier transform is also an atomic tempered measure supported in the same set. With the paper's Fourier normalisation

\[
\widehat f(\xi)=\int_{\mathbb R}f(x)e^{-2\pi i x\xi}\,dx,
\]

the four Fourier eigenspaces have dimensions

\[
(\dim E_1,\dim E_{-1},\dim E_i,\dim E_{-i})=
\begin{cases}
(1,0,0,1),&0<\theta\le 1/8,\\
(0,0,0,1),&1/8<\theta\le 3/8,\\
(0,0,0,0),&3/8<\theta<1.
\end{cases}
\]

The following feasibility summary records the preimplementation audit. The project has since
implemented the listed project-specific bridges locally, but the summary is retained to explain
the architecture and original risk assessment. The paper rests on four areas whose audited
mathlib coverage was uneven:

1. Fourier analysis on Schwartz functions and tempered distributions: substantially available.
2. Complex Gaussians as *bundled Schwartz functions* and their totality: partly missing upstream
   at the time, and now supplied by project modules.
3. Dedekind eta, real powers, exact transformation laws, and half-integral/real-weight automorphy:
   eta itself existed, while the then-unpackaged transformation and multiplier layer is now
   supplied by project modules.
4. The level-4 modular quotient and cusp argument: integer-weight modular-form infrastructure was
   available, while the project-specific bridge from the paper's `T`/`U` laws to `Γ₀(4)` and the
   explicit cusp-`1/2` control had to be implemented locally and are now complete.

The recommended architecture is therefore:

- formalise the theorem first for explicit polynomial-growth atomic coefficient data interpreted as tempered distributions;
- prove the measure/atomic-Radon interpretation as a separate interface layer;
- develop only the minimal real-weight automorphy API needed for weights `1/2` and `3/2`, while proving the paper's general rigidity statement for `0 < κ < 2` where this avoids duplication;
- turn the quotient `R = f / Φ` into a standard **weight-zero** mathlib modular form and invoke `ModularForm.eq_const_of_weight_zero`, rather than formalising the compact Riemann surface `X₀(4)` from first principles;
- treat the appendix's theta-group valence proof as an independent verification, not as a prerequisite for the principal theorem.

The work should be delivered through dependency-gated milestones. Every milestone below has explicit exit criteria, so later analytic work is not built on unverified normalisation or topology assumptions.

## 2. Scope and formal statement

### 2.1 In scope

The principal deliverable is a no-`sorry` Lean theorem corresponding to the paper's main classification, including:

- the support set `Λθ`;
- atomic tempered distributions with physical and Fourier support contained in `Λθ`;
- the four Fourier sectors `1`, `-1`, `i`, `-i`;
- explicit eta-product generators in the surviving sectors;
- uniqueness and vanishing statements;
- the endpoint cases `θ = 1/8` and `θ = 3/8`;
- the resulting finite-dimensionality and dimension formula.

The formalisation should preserve the convention-dependent conclusion that the odd generator has Fourier eigenvalue **`-i`**, not `i`.

### 2.2 Deliberately out of scope for the first complete proof

The first release need not include:

- the excluded endpoint `θ = 0`, where the odd construction contains `δ'_0` and is no longer an atomic Radon measure;
- the non-diagonal problem with physical support `Λθ` and Fourier support `Λθ'`;
- level `4N` generalisations;
- a classification for arbitrary locally finite support containers;
- the appendix's independent theta-group valence formula, which is supplied by the separate
  `MeyerProblemAppendix` target rather than the principal proof target;
- the special-value character-comb identities, except as optional regression tests;
- a general-purpose theory of arbitrary real-weight modular forms if a smaller project-specific interface suffices.

### 2.3 Representation decision: distributions first, measures second

Mathlib's `ComplexMeasure` is a globally finite-valued vector measure. The paper allows locally finite complex Radon measures such as Dirac combs, whose total variation on all of `ℝ` can be infinite. Encoding the main theorem directly as a theorem about `ComplexMeasure ℝ` would therefore be the wrong abstraction.

For the fixed discrete container `Λθ`, use an explicit atomic data structure:

```lean
structure ShiftedAtomicData (θ : ℝ) where
  pos : ℕ → ℂ
  neg : ℕ → ℂ
  polyGrowth : PolynomialGrowth pos ∧ PolynomialGrowth neg
```

and define its action on a Schwartz function by an absolutely convergent series:

```lean
noncomputable def ShiftedAtomicData.toTemperedDistribution
    (hθ : 0 < θ) (a : ShiftedAtomicData θ) : TemperedDistribution ℝ ℂ :=
  -- φ ↦ ∑' n, a.pos n * φ (r θ n) + a.neg n * φ (-r θ n)
```

This gives an exact formal model of every atomic tempered measure in the theorem. A later interface can package locally finite atomic Radon data, total variation on compact sets, and integration against compactly supported continuous functions. The classification itself should not wait for a general locally finite complex-measure API.

### 2.4 Suggested top-level Lean API

Names may be adjusted during implementation, but the theorem boundaries should remain stable.

```lean
namespace MeyerProblem

noncomputable section
open Complex FourierTransform MeasureTheory

/-- `sqrt (n + θ)`, with `n` coerced to `ℝ`. -/
def shiftedRadius (θ : ℝ) (n : ℕ) : ℝ := Real.sqrt (n + θ)

/-- The prescribed support container `Λθ`. -/
def shiftedRootSet (θ : ℝ) : Set ℝ :=
  {x | ∃ n : ℕ, x = shiftedRadius θ n ∨ x = -shiftedRadius θ n}

/-- Polynomially growing sequences. Use a reusable predicate rather than
    storing an arbitrary asymptotic proof in every later definition. -/
def PolynomialGrowth (a : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ n, ‖a n‖ ≤ C * (n + 1 : ℝ) ^ N

structure ShiftedAtomicData (θ : ℝ) where
  pos : ℕ → ℂ
  neg : ℕ → ℂ
  pos_polyGrowth : PolynomialGrowth pos
  neg_polyGrowth : PolynomialGrowth neg

noncomputable def ShiftedAtomicData.toTemperedDistribution
    {θ : ℝ} (hθ : 0 < θ) (a : ShiftedAtomicData θ) :
    TemperedDistribution ℝ ℂ := by
  -- implementation
  sorry

/-- Atomic data whose Fourier transform is again represented in the same
    shifted-root container. -/
structure MeyerData (θ : ℝ) (hθ : 0 < θ) extends ShiftedAtomicData θ where
  fourierData : ShiftedAtomicData θ
  fourier_eq :
    𝓕 (toShiftedAtomicData.toTemperedDistribution hθ) =
      fourierData.toTemperedDistribution hθ

/-- Fourier eigensector, preferably implemented as a linear subspace of
    coefficient data or as a subtype with a linear equivalence to one. -/
def FourierSector (θ : ℝ) (ω : ℂ) : Submodule ℂ (ShiftedAtomicData θ) :=
  -- data with `𝓕 T = ω • T`
  by sorry
```

The final result should be exposed in structural form before deriving dimensions:

```lean
/-- The explicit even eta-product generator. -/
noncomputable def evenGenerator
    (θ : ℝ) (hθ0 : 0 < θ) (hθ8 : θ ≤ 1 / 8) : ShiftedAtomicData θ := by
  sorry

/-- The explicit odd eta-product generator. -/
noncomputable def oddGenerator
    (θ : ℝ) (hθ0 : 0 < θ) (hθ38 : θ ≤ 3 / 8) : ShiftedAtomicData θ := by
  sorry

theorem evenSector_eq_span
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hθ8 : θ ≤ 1 / 8) :
    FourierSector θ 1 = Submodule.span ℂ {evenGenerator θ hθ0 hθ8} := by
  sorry

theorem evenSector_eq_bot
    {θ : ℝ} (hθ8 : 1 / 8 < θ) (hθ1 : θ < 1) :
    FourierSector θ 1 = ⊥ := by
  sorry

theorem minusOneSector_eq_bot
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    FourierSector θ (-1) = ⊥ := by
  sorry

theorem oddSector_eq_span
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hθ38 : θ ≤ 3 / 8) :
    FourierSector θ (-Complex.I) = Submodule.span ℂ {oddGenerator θ hθ0 hθ38} := by
  sorry

theorem oddSector_eq_bot
    {θ : ℝ} (hθ38 : 3 / 8 < θ) (hθ1 : θ < 1) :
    FourierSector θ (-Complex.I) = ⊥ := by
  sorry

theorem plusISector_eq_bot
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    FourierSector θ Complex.I = ⊥ := by
  sorry
```

Then derive `Module.finrank` statements and the dimension of the direct sum. Structural `eq_span`/`eq_bot` theorems are more useful than a dimension formula alone and make nonzeroness explicit.

## 3. Proof audit of the paper

The source contains one paper, with LaTeX and PDF versions. Its principal proof has the following dependency structure.

| Paper component | Mathematical role | Lean status / expected work | Risk |
|---|---|---|---|
| Fourier invariance and four projectors | Algebraic decomposition into eigenvalues `±1, ±i` | General linear algebra plus Fourier-fourth-power lemma | Low–medium |
| Parity from `𝓕² = reflection` | Identifies even and odd sectors | Need exact theorem under mathlib normalisation | Low–medium |
| Gap estimate for `Λθ` | Isolates each atom with a scaled bump | Elementary real inequalities and square roots | Low |
| Temperedness iff polynomial atom growth | Converts distribution continuity to coefficient bounds and back | New project theorem; topology estimates are nontrivial | Medium–high |
| Complex Gaussian Fourier formula | Produces Fricke transformation | Integral formula exists; bundled Schwartz object and branch normalisation need work | High |
| Totality of even/odd scaled Gaussians | Makes Gaussian pairings determine a distribution | Hermite density or an alternative uniqueness theorem is likely new | High |
| Measure–series correspondence | Equivalence between eigendistributions and `A^ε_{κ,θ}` | New, but straightforward after previous two rows | Medium |
| Canonical eta logarithm | Makes arbitrary real powers unambiguous | Eta/nonvanishing exists; logarithm and exact transformations need work | High |
| `Φ_{κ,θ}` product and `T`, `W₄` laws | Constructs candidate forms | New calculations on top of eta | Medium–high |
| Projective `Γ₀(4)` automorphy | Extends generator laws to the group | Need group-generation theorem and logarithmic cocycle | High |
| Three cusp expansions | Establishes orders `θ, θ, κ/2-2θ` | `∞` and `0` moderate; `1/2` is delicate | High |
| Real-weight coefficient bound | Proves eta coefficients have polynomial growth | New finite-index/fundamental-domain estimate | High |
| Quotient rigidity | Shows every form is scalar multiple of `Φ` or zero | Can reuse weight-zero modular-form constancy after cusp work | Medium–high |
| Explicit generators and dimensions | Transfers rigidity back to measures | Mostly assembly | Low |
| Theta-group valence appendix | Independent upper-bound check | Completed six-piece contour, orbit mass, and generalized argument-principle proof | Complete; isolated optional target |

The critical path is not the final linear algebra. It is the chain

```text
Gaussian as Schwartz
  → Gaussian transform + totality
  → measure/series correspondence
  → eta exact transformations
  → Γ₀(4) automorphy and cusp 1/2
  → quotient is a weight-zero modular form
  → rigidity
```

## 4. Historical mathlib audit

This preimplementation audit is intentionally dated and is retained as a design record. Its API
assumptions have been revalidated against the pinned Lean `v4.34.0-rc1` and mathlib commit
`4fae4090fac768a5f28c40290d3b3b80a1365c1a`; the gaps below describe missing upstream bridges at
the time of planning, not missing project proofs.

### 4.1 Reusable infrastructure

The following current mathlib components should be reused rather than reimplemented:

- `Mathlib.Analysis.Distribution.SchwartzSpace.Fourier`
  - continuous Fourier transform on Schwartz space;
  - Fourier continuous linear equivalence;
  - derivative/Fourier identities;
  - self-adjointness and Plancherel results.
- `Mathlib.Analysis.Distribution.TemperedDistribution`
  - tempered distributions as continuous linear functionals on Schwartz space;
  - Fourier transform instance by duality.
- `Mathlib.Analysis.Distribution.Support`
  - distributional support and Dirac support lemmas such as `Distribution.dsupport_delta`.
- `Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform`
  - complex Gaussian integral and function-level Fourier-transform formulas, including `fourierIntegral_gaussian` and `fourier_gaussian_pi`.
- `Mathlib.NumberTheory.ModularForms.DedekindEta`
  - Dedekind eta product, nonvanishing, differentiability, and logarithmic derivative.
- `Mathlib.NumberTheory.ModularForms.QExpansion`
  - periodic functions, cusp functions, q-expansions, horizontal-line coefficient formulas, and analytic extension at infinity.
- `Mathlib.NumberTheory.ModularForms.CongruenceSubgroups`
  - `Γ₀(N)` and arithmetic/finite-index infrastructure.
- `Mathlib.NumberTheory.ModularForms.Basic`, `IsBoundedAtImInfty`, and related files
  - integer-weight modular and cusp forms, slash invariance, and cusp boundedness.
- `Mathlib.NumberTheory.ModularForms.NormTrace`
  - `ModularForm.eq_const_of_weight_zero`, the preferred final constancy theorem.
- `Mathlib.NumberTheory.ModularForms.Bounds`
  - techniques and lemmas for modular-form growth and q-coefficient bounds, even if the real-weight proof needs a local adaptation.
- `Mathlib.Analysis.Complex.UpperHalfPlane.*`
  - the upper half-plane, Möbius actions, and q-parameter infrastructure.
- `Mathlib.Topology.LocallyFinite`
  - locally finite families, useful for the atomic support interface.

### 4.2 Historical upstream gaps, now closed locally

The roadmap originally budgeted for these bridges. Each has since been discharged in the project
modules documented by [`docs/declaration-index.md`](docs/declaration-index.md):

1. **Gaussian bundled as a Schwartz function.** Mathlib issue `leanprover-community/mathlib4#33072`, “The Gaussian as a Schwartz function,” remains open at the audit date. The function-level Fourier integral is present, but the paper needs `z ↦ g_z` and `z ↦ x g_z` as Schwartz functions, including parameter differentiability/holomorphy.
2. **Totality of scaled Gaussians in even/odd Schwartz space.** No existing theorem was identified in the audit. This may require Hermite-function density or a new direct separation argument.
3. **Dedekind eta transformation laws.** The current `DedekindEta` module exposes eta, nonvanishing, differentiability, and its logarithmic derivative, but not the exact `T` and `S` laws used by the paper.
4. **Real-weight multiplier systems.** Mathlib's standard `ModularForm Γ k` is indexed by an integer weight `k : ℤ`; the paper initially uses real weights and canonical logarithms.
5. **Generation of projective `Γ₀(4)` by `T` and `U`.** This specific presentation was not located in mathlib and should be treated as a new group-theoretic lemma.
6. **Locally finite complex Radon measures of infinite total variation.** Mathlib's `ComplexMeasure` is not the correct direct type for a global Dirac comb. The fixed-container coefficient representation avoids this blocker.
7. **The exact cusp `1/2` eta calculation.** This is project-specific and must preserve the paper's corrected modulus `|C₃| = 2⁻¹/²`.

### 4.3 Upstream-versus-local policy

Develop missing generic results in local modules first, with APIs suitable for upstreaming. Open upstream pull requests only after the project has a working consumer. Likely upstream candidates are:

- one-dimensional and general positive-definite Gaussians as `SchwartzMap`;
- their Fourier transform in bundled form;
- reusable parameter-continuity/holomorphy lemmas for Schwartz maps;
- eta `T` and `S` transformations;
- small generic lemmas about polynomially weighted Dirac sums as tempered distributions.

Project-specific definitions such as `Φ_{κ,θ}`, the shifted-root data, and the cusp `1/2` calculation should remain in this repository unless they naturally generalise.

## 5. Architectural decisions

### 5.1 Pin normalisation before any theorem work

Create a dedicated file containing executable theorem checks for the Fourier convention. Do not infer signs from mathematical memory.

Required normalisation lemmas:

```lean
#check SchwartzMap.fourierTransformCLE
#check TemperedDistribution.instFourierTransform

lemma fourier_sq_eq_reflection (T : TemperedDistribution ℝ ℂ) :
    𝓕 (𝓕 T) = reflect T := by
  ...

lemma fourier_pow_four (T : TemperedDistribution ℝ ℂ) :
    𝓕 (𝓕 (𝓕 (𝓕 T))) = T := by
  ...
```

Also formalise a small independent sign test based on the alternating half-integer comb at `θ = 1/4`, or a finite periodic approximation, so that the intended odd eigenvalue `-i` is protected by regression tests.

### 5.2 Separate three object layers

Use three layers with explicit equivalences:

1. **Coefficient layer:** polynomial-growth sequences at `±r_n`.
2. **Distribution layer:** their canonical tempered-distribution interpretation.
3. **Measure-facing layer:** locally finite atomic Radon data and its action on compactly supported functions.

The principal proof should live at layers 1–2. Layer 3 proves that the formal statement matches the paper's language.

### 5.3 Bundle parity-specific data

After the general coefficient layer, introduce:

```lean
structure EvenAtomicData (θ : ℝ) where
  coeff : ℕ → ℂ
  polyGrowth : PolynomialGrowth coeff

structure OddAtomicData (θ : ℝ) where
  coeff : ℕ → ℂ
  polyGrowth : PolynomialGrowth coeff
```

with

```lean
even:  ∑ a_n (δ_{r_n} + δ_{-r_n})
odd:   ∑ a_n (δ_{r_n} - δ_{-r_n}).
```

This mirrors the paper, simplifies the Gaussian pairing, and eliminates repeated parity side conditions.

### 5.4 Define shifted q-series directly, not through fractional formal powers

For real `θ`, avoid forcing `q^θ` into an ordinary `PowerSeries`. Define

```lean
noncomputable def shiftedQSeries
    (θ : ℝ) (c : ℕ → ℂ) (z : UpperHalfPlane) : ℂ :=
  ∑' n, c n * Complex.exp (2 * Real.pi * Complex.I * (n + θ) * z)
```

and prove normal convergence on compact subsets under polynomial growth. Ordinary q-expansion infrastructure can be used after dividing out the `exp(2πiθz)` prefactor or once a function is genuinely periodic.

### 5.5 Keep the real-weight package minimal

Introduce a small project namespace, for example `MeyerProblem.RealWeight`, with:

- a holomorphic logarithm of the automorphy factor;
- a cocycle law;
- a unitary character;
- an automorphy predicate for a function on the upper half-plane;
- a definition of holomorphy/boundedness at the three needed cusps.

Do not initially attempt to replace mathlib's integer-weight modular-form hierarchy. The only object that must enter standard `ModularForm` is the quotient `R`, whose weight is zero and whose multiplier has cancelled.

### 5.6 Use quotient rigidity, not the valence appendix, for the main proof

The quotient proof is better aligned with existing mathlib because:

- q-expansion and cusp boundedness infrastructure already exists;
- weight zero fits standard `ModularForm` exactly;
- `ModularForm.eq_const_of_weight_zero` avoids formalising compactness of `X₀(4)` directly;
- the independently completed theta-group route additionally contains a fundamental domain,
  orbifold zero orders, exact contour weights, a generalized argument principle, and an area
  calculation.

The valence route is therefore retained as a separate cross-check rather than a dependency of the
principal proof.

## 6. Historical proposed repository layout (superseded)

This sketch records the original decomposition and is not the current file inventory. The
authoritative principal and appendix module surfaces, including the current focused-check
inventory, are maintained in [`docs/declaration-index.md`](docs/declaration-index.md) and the
public/test import roots.

```text
MeyerProblem.lean
MeyerProblem/
  Basic.lean
  PolynomialGrowth.lean
  FourierNormalization.lean

  Atomic/
    ShiftedRoots.lean
    Data.lean
    TemperedDistribution.lean
    Support.lean
    TemperedGrowth.lean
    Sectors.lean
    Radon.lean

  Gaussian/
    Schwartz.lean
    Fourier.lean
    ParameterHolomorphy.lean
    Totality.lean

  Series/
    ShiftedQSeries.lean
    AutomorphicSeries.lean
    MeasureSeriesCorrespondence.lean

  Eta/
    CanonicalLog.lean
    Transformations.lean
    RealPowers.lean
    GeneralizedProduct.lean

  Modular/
    Matrices.lean
    Gamma0Four.lean
    RealWeightAutomorphy.lean
    Cusps.lean
    CuspHalf.lean
    EtaCoefficientGrowth.lean
    WeightZeroQuotient.lean
    Rigidity.lean

  Classification/
    Generators.lean
    SectorTransfer.lean
    Thresholds.lean
    Main.lean

  Checks/
    ...                          -- superseded; see docs/declaration-index.md and test roots

  Appendix/
    ThetaGroup.lean              -- independent theta-group geometry
    Valence.lean                 -- valence statement and consequences
    ThetaBoundary.lean           -- six-piece contour and argument-principle data
    ThetaWinding.lean            -- interior, exterior, arc, and elliptic winding weights
    ThetaHalfWeights.lean        -- exact paired vertical half-weights
    ThetaOrbitMass.lean          -- projective-orbit divisor bookkeeping
    ThetaPVAssembly.lean         -- synchronized principal-value evaluation
    ThetaValenceFormula.lean     -- independent final assembly

docs/
  ci-cd-flow.md                  -- required development and release flow
  proof-dependency-map.md         -- checked source-to-declaration map
  normalization-and-branches.md   -- Fourier, q-series, and logarithm convention lock
  declaration-index.md            -- stable public entry points
```

Keep imports acyclic and narrow. `MeyerProblem.lean` should import only the stable public theorem modules, not experimental appendix/check files.

## 7. Dependency graph

```text
Project bootstrap
  |
  +--> Fourier normalisation lock
  |
  +--> Shifted-root geometry ----> atomic coefficient data
  |                                  |
  |                                  +--> Dirac-sum tempered distribution
  |                                  +--> support lemmas
  |                                  +--> growth equivalence
  |                                  +--> sector decomposition/parity
  |
  +--> Gaussian Schwartz object ----> Gaussian Fourier identities
  |                                  |
  |                                  +--> Gaussian totality
  |                                           |
  |                                           +--> measure-series correspondence
  |
  +--> Dedekind eta canonical log ---> exact T/S transformations
                                     |
                                     +--> real powers
                                     +--> generalized eta product Φ
                                              |
  Γ₀(4) group lemmas -------------------------+
     |                                        |
     +--> full automorphy --------------------+
     +--> cusp representatives/widths         |
                                              +--> cusp expansions
                                              +--> coefficient growth/existence

measure-series correspondence + eta existence + cusp estimates
  |
  +--> weight-zero quotient modular form
           |
           +--> constancy/rigidity
                    |
                    +--> explicit generators
                    +--> sector classification
                    +--> dimension theorem
                    +--> atomic Radon interface theorem

Optional: theta-group valence check (after main classification)
```

No milestone should begin before all incoming dependencies have passed their exit criteria.

## 8. Detailed implementation roadmap

## Milestone 0 — Project bootstrap and reproducibility

### Goals

- Turn the repository into a reproducible Lean project.
- Pin Lean and mathlib commits.
- Establish local pre-commit verification, pull-request verification, owner approval, a durable
  merged-`main` CI record, and the no-`sorry` policy documented in `docs/ci-cd-flow.md`.
- Record the exact Fourier convention used by the pinned mathlib revision.

### Work

1. Add `lean-toolchain`.
2. Add a Lake manifest with mathlib pinned to an exact commit.
3. Add `MeyerProblem.lean` and the directory skeleton.
4. Add one canonical local check script running at least:
   - `lake build`;
   - every configured Lean test or executable check;
   - mathlib linting for public declarations where practical;
   - a check rejecting `sorry`, `admit`, and `axiom` in production modules, with an explicit allowlist for temporary spike files if absolutely necessary.
5. Add a version-controlled pre-commit hook that calls the canonical check script and rejects commits when it fails. Document hook installation for a clean checkout.
6. Protect `main`: require pull requests, disable direct and automatic merges, restrict merging to the repository owner, and require the explicit owner sign-off defined in `docs/ci-cd-flow.md`.
7. Add a GitHub Actions workflow that calls the same check script for pull requests targeting
   `main`, for pushes to `main`, and by manual dispatch. The pull-request run verifies the proposed
   merge before it is accepted; the push run gives the merged commit a durable server-side record.
8. Add a `README` section documenting setup, the theorem, the pinned versions, and the CI/CD flow.
9. Add `FourierNormalization.lean` with checks and small lemmas fixing notation.

### Exit criteria

- A clean checkout builds locally and in the pull-request workflow.
- Exact Lean/mathlib revisions are recorded.
- The pre-commit hook blocks an intentionally failing local Lean check.
- `main` accepts only owner-approved pull-request merges whose exact head commit passed the
  canonical local check and whose proposed merge passed the pull-request workflow.
- The local hook, pull-request workflow, and merged-`main` workflow invoke the same canonical
  check script.
- The Fourier transform used in all later files is a single named definition/notation.
- A proof of `𝓕² = reflection` and `𝓕⁴ = id` is available for the chosen tempered-distribution type, or a clearly isolated blocker issue documents the missing bridge.

## Milestone 1 — Shifted-root geometry

### Goals

Formalise `r_n = sqrt(n + θ)`, `Λθ`, discreteness on compact sets, symmetry, and the polynomial gap estimate.

### Definitions

```lean
def shiftedRadius (θ : ℝ) (n : ℕ) : ℝ
def shiftedRootSet (θ : ℝ) : Set ℝ
def positiveShiftedRootSet (θ : ℝ) : Set ℝ
```

### Theorem checklist

- `shiftedRadius_pos` for `0 < θ`.
- `shiftedRadius_ne_zero`.
- `shiftedRadius_strictMono`.
- `shiftedRadius_sq`.
- `shiftedRadius_succ_sub`:
  \[
  r_{n+1}-r_n=1/(r_{n+1}+r_n).
  \]
- upper and lower comparison with `sqrt (n+1)`.
- local finiteness / finite intersection with every bounded interval.
- symmetry `-Λθ = Λθ`.
- injectivity of the positive and negative parametrisations and disjointness for `θ>0`.
- explicit gap bound, preferably with a concrete usable constant rather than an existential one:
  \[
  \operatorname{dist}(\lambda,\Lambda_\theta\setminus\{\lambda\})
  \ge c_\theta/(1+|\lambda|).
  \]

A concrete value such as `min (1/4) (sqrt θ)` may simplify downstream proof terms; optimise for ease of formal proof, not sharpness.

### Exit criteria

- Every support point has a formally defined isolating interval whose radius is bounded below by a reciprocal polynomial in the point.
- Lean can prove that a compact set meets `Λθ` in a finite set.

## Milestone 2 — Polynomial-growth atomic data and tempered distributions

### Goals

Construct the atomic distributions and prove the paper's growth equivalence.

### Work package 2A: reusable polynomial growth

Define a predicate with closure lemmas under:

- addition, subtraction, scalar multiplication;
- multiplication/division by `shiftedRadius θ n` when `θ>0`;
- reindexing by finite changes;
- norm comparison;
- products with sequences of known polynomial growth.

Provide summability lemmas of the form

```lean
lemma summable_poly_mul_schwartz_eval
    (ha : PolynomialGrowth a) (φ : SchwartzMap ℝ ℂ) :
    Summable (fun n => a n * φ (shiftedRadius θ n)) := ...
```

using arbitrary Schwartz decay order.

### Work package 2B: atomic distribution constructor

Define general, even, and odd constructors. Prove:

- linearity in coefficients;
- continuity with an explicit Schwartz seminorm bound;
- evaluation formula;
- injectivity, using isolating bump functions;
- compatibility with reflection;
- distributional support is contained in `Λθ`.

For injectivity, use compactly supported smooth bumps centred at one atom, scaled by the gap estimate. The proof should be packaged as a reusable `coefficient_eq_pairing_bump` lemma.

### Work package 2C: growth equivalence

Prove both directions:

1. polynomial growth implies the Dirac series is tempered;
2. if an atomic functional on the shifted-root support is tempered, its atom coefficients have polynomial growth.

The reverse direction requires:

- a fixed `C_c^∞` bump with value `1` at zero;
- rescaling/translation as a Schwartz map;
- derivative seminorm estimates under scaling;
- application of continuity of the tempered distribution.

Formal theorem target:

```lean
theorem atomic_tempered_iff_polynomialGrowth
    (hθ : 0 < θ) (uPos uNeg : ℕ → ℂ) :
    IsTemperedShiftedAtomic θ uPos uNeg ↔
      PolynomialGrowth uPos ∧ PolynomialGrowth uNeg := ...
```

### Exit criteria

- `EvenAtomicData θ` and `OddAtomicData θ` inject linearly into `TemperedDistribution ℝ ℂ`.
- Their evaluations on Schwartz functions reduce to absolutely convergent coefficient sums.
- Coefficients can be recovered by explicit local test functions.
- The growth equivalence is complete with no classical-measure assumptions.

## Milestone 3 — Fourier sectors, projectors, and parity

### Goals

Formalise the purely algebraic reduction before beginning modular analysis.

### Work

1. Define the space of shifted-root atomic distributions whose Fourier transform is also represented by shifted-root atomic data.
2. Prove invariance under Fourier and its powers.
3. Define the four projectors
   \[
   P_\omega=\frac14\sum_{j=0}^3\omega^{-j}\mathcal F^j.
   \]
4. Prove projector idempotence, pairwise orthogonality, sum-to-identity, and range characterisation.
5. Prove the algebraic direct sum of the four sectors without assuming finite dimensionality.
6. Derive parity from `𝓕² = reflection`.
7. Build linear equivalences from the `±1` sectors to even data and from the `±i` sectors to odd data.

### Lean design note

Use a finite type for fourth roots of unity if this makes orthogonality cleaner:

```lean
inductive FourierEigenvalue
| one | negOne | I | negI

def FourierEigenvalue.value : FourierEigenvalue → ℂ
```

Alternatively, index by `z : ℂ` with `z ^ 4 = 1`; the finite inductive type usually gives simpler exhaustive proofs and avoids rewriting arbitrary roots.

### Exit criteria

- A theorem equivalent to the paper's Proposition 2.2 is proved.
- Sector elements are definitionally or via an equivalence represented by one coefficient sequence with the correct parity.
- All later files can work sector-by-sector.

## Milestone 4 — Complex Gaussians in Schwartz space

### Goals

Create the exact Schwartz functions used by the paper and prove their Fourier formulas under the pinned convention.

### Definitions

For `z : UpperHalfPlane`:

```lean
noncomputable def gaussian (z : UpperHalfPlane) : SchwartzMap ℝ ℂ :=
  x ↦ Complex.exp (2 * Real.pi * Complex.I * z * x^2)

noncomputable def oddGaussian (z : UpperHalfPlane) : SchwartzMap ℝ ℂ :=
  x ↦ x * gaussian z x

noncomputable def W4 (z : UpperHalfPlane) : UpperHalfPlane :=
  -1 / (4 * z)
```

### Work package 4A: Schwartz estimates

Prove that for `Im z > 0`, every derivative is a polynomial times an exponentially decaying real Gaussian. Package a general helper theorem:

```lean
lemma polynomial_mul_cexp_neg_quadratic_schwartz
    (P : Polynomial ℂ) {a : ℝ} (ha : 0 < a) :
    IsSchwartzMap ℝ ℂ (fun x => P.eval x * Complex.exp (-a * x^2)) := ...
```

Then instantiate it for complex `z` by bounding the norm with `exp (-2π Im(z) x²)`.

### Work package 4B: Fourier formulas

Adapt mathlib's function-level Gaussian theorem to bundled Schwartz maps and prove exact branch identities:

\[
\widehat{g_z}(\xi)=(-2iz)^{-1/2}g_{-1/(4z)}(\xi),
\]

\[
\widehat{xg_z}(\xi)=\frac{\xi}{2z}(-2iz)^{-1/2}g_{-1/(4z)}(\xi).
\]

Define the square root through a named logarithm on the right half-plane, rather than relying on simplification of unconstrained `Complex.cpow` branches.

### Work package 4C: parameter regularity

Prove that `z ↦ gaussian z` and `z ↦ oddGaussian z` are continuous/holomorphic as maps into the Schwartz space, at least to the strength needed to differentiate distribution pairings. A practical route is:

- prove uniform Schwartz seminorm bounds on compact subsets of the upper half-plane;
- prove each parameter derivative explicitly;
- apply a locally uniform differentiability theorem for maps into a complete locally convex space, or prove only the scalar pairing holomorphy directly.

The scalar-pairing-only route is acceptable if it substantially lowers infrastructure cost:

```lean
lemma holomorphic_pair_gaussian
    (T : TemperedDistribution ℝ ℂ) :
    Differentiable ℂ (fun z : UpperHalfPlane => T (gaussian z)) := ...
```

### Exit criteria

- Both Gaussian objects are bundled `SchwartzMap`s.
- Both Fourier formulas compile with the intended constants.
- Parameter differentiation through every tempered-distribution pairing is justified.

## Milestone 5 — Totality of scaled Gaussians

### Goals

Prove that Gaussian pairings determine even and odd tempered distributions.

### Preferred route: Hermite density

1. Define one-dimensional Hermite functions as polynomial-Gaussians in Schwartz space.
2. Reuse existing Hermite polynomial identities where available.
3. Prove that derivatives in the scale parameter generate all even or odd polynomial-Gaussians.
4. Prove that Hermite functions span a dense subspace of Schwartz space, separately by parity.
5. Deduce:

```lean
theorem even_eq_zero_of_pair_gaussian_eq_zero
    {T : TemperedDistribution ℝ ℂ} (hEven : IsEven T)
    (h : ∀ t : ℝ, 0 < t → T (realGaussian t) = 0) : T = 0

theorem odd_eq_zero_of_pair_oddGaussian_eq_zero
    {T : TemperedDistribution ℝ ℂ} (hOdd : IsOdd T)
    (h : ∀ t : ℝ, 0 < t → T (xRealGaussian t) = 0) : T = 0
```

### Mandatory spike: compare an alternative uniqueness proof

Before committing to a full Hermite basis formalisation, attempt a bounded spike for a direct proof via a Laplace transform after the change of variables `u = x²`. Evaluate:

- whether pushforward of an even tempered distribution under `x ↦ x²` is already supported by mathlib;
- whether a uniqueness theorem for Laplace transforms of distributions is available or easier to establish;
- whether parity and the factor `x` in the odd case introduce singular behaviour at zero.

Choose the route with the smaller foundational footprint, but record the decision in `docs/` and keep the theorem API above unchanged.

### Exit criteria

- The annihilator of all scaled even Gaussians in the even tempered-distribution subspace is zero.
- The analogous odd statement is proved.
- No later proof relies on an informal “Gaussians are total” assertion.

## Milestone 6 — Shifted holomorphic series spaces

### Goals

Formalise the paper's spaces `A^ε_{κ,θ}` without prematurely building a universal real-weight modular-form hierarchy.

### Definition

A bundled object should contain:

- coefficients `c : ℕ → ℂ`;
- polynomial growth;
- the normally convergent shifted q-series;
- weight `κ : ℝ`, shift `θ : ℝ`, sign `ε ∈ {±1}`;
- `T` and `W₄` transformation laws.

Suggested shape:

```lean
structure AutomorphicSeries (κ θ : ℝ) (ε : SignType) where
  coeff : ℕ → ℂ
  polyGrowth : PolynomialGrowth coeff
  toFun : UpperHalfPlane → ℂ := shiftedQSeries θ coeff
  holomorphic : MDiff toFun
  transform_T : ∀ z, toFun (T • z) = exp (2 * π * I * θ) * toFun z
  transform_W4 : ∀ z, toFun (W4 z) = ε * rightHalfPlanePow (-2 * I * z) κ * toFun z
```

`transform_T` is mathematically automatic from the series but should still be a named theorem.

### Theorem checklist

- normal convergence on compact subsets;
- termwise differentiation;
- injectivity of the coefficient-to-function map;
- vector-space/submodule structure;
- boundary growth from polynomial coefficients:
  \[
  |f(u+iv)|\ll v^{-M-1},\qquad 0<v\le1;
  \]
- scaling and division-by-`r_n` preserve polynomial growth.

### Exit criteria

- `AutomorphicSeries κ θ ε` is a usable complex vector space.
- The series has a stable coefficient API and a horizontal-line bound.

## Milestone 7 — Measure–series correspondence

### Goals

Prove the paper's Proposition 3.3 as linear equivalences.

### Even correspondence

For an even atomic distribution

\[
\mu=\sum a_n(\delta_{r_n}+\delta_{-r_n}),
\]

define

\[
F_\mu(z)=\sum a_n q^{n+\theta}.
\]

Use `⟨μ,g_z⟩ = 2F_μ(z)` and the Gaussian transform to prove:

```lean
noncomputable def evenSectorEquivAutomorphicSeries
    (ω : FourierEigenvalue) (hω : ω = .one ∨ ω = .negOne) :
    EvenFourierSector θ ω ≃ₗ[ℂ]
      AutomorphicSeries (1 / 2) θ (evenSign ω) := ...
```

### Odd correspondence

For

\[
\mu=\sum a_n(\delta_{r_n}-\delta_{-r_n}),
\]

define

\[
G_\mu(z)=\sum a_n r_n q^{n+\theta}.
\]

Prove `⟨μ,xg_z⟩ = 2G_μ(z)` and the sign relation

\[
G_\mu(W_4z)=i\omega(-2iz)^{3/2}G_\mu(z).
\]

The converse divides coefficients by `r_n`; use `θ>0` to avoid zero.

### Normalisation lock

Add explicit theorems:

```lean
@[simp] theorem odd_w4_sign_of_fourier_negI : i * (-i) = 1 := by norm_num
@[simp] theorem fourier_eigenvalue_of_odd_w4_plus : ... = -Complex.I := ...
```

so the crucial sign does not remain hidden in simplifier behaviour.

### Exit criteria

- Linear equivalences exist for all four sectors.
- The inverse maps are proved, not merely constructed up to equality of Gaussian pairings.
- Totality is the only uniqueness input.

## Milestone 8 — Canonical eta logarithm and real powers

### Goals

Create an exact branch-controlled eta API sufficient for arbitrary real exponents.

### Work package 8A: canonical logarithm

Define on the upper half-plane

\[
\ell(z)=\pi iz/12+\sum_{m\ge1}\operatorname{Log}(1-e^{2\pi imz}),
\]

using the disk branch of `Log`. Prove:

- normal convergence on compact subsets;
- holomorphy;
- `exp (ell z) = eta z`;
- reality on the positive imaginary axis;
- uniqueness under the chosen normalisation.

An alternative is to obtain a holomorphic logarithm from eta nonvanishing and then fix its additive `2πiℤ` ambiguity at `z=i`. The explicit product logarithm is preferable because it also supports the `T` law and q-product expansion directly.

### Work package 8B: exact transformations

Prove

\[
\ell(z+1)=\ell(z)+\pi i/12,
\]

\[
\ell(-1/z)=\ell(z)+\tfrac12\operatorname{Log}_R(-iz).
\]

For the inversion law, viable proof routes are:

1. formalise the classical eta transformation directly;
2. use `logDeriv_eta_eq_E2`, the transformation of `E₂`, show the difference has derivative zero, and evaluate the constant at `z=i`;
3. derive it from a theta/Poisson summation identity if that path is already available after Gaussian work.

Choose the route with the smallest new dependency. In all cases, the theorem must state the exact additive constant, not equality modulo `2πiℤ`.

### Work package 8C: real powers

Define

```lean
noncomputable def etaRealPow (r : ℝ) (z : UpperHalfPlane) : ℂ :=
  Complex.exp (r * etaLog z)
```

and prove multiplication, nonvanishing, holomorphy, q-product, and exact `T`/`S` laws. Avoid rewriting it as unconstrained `eta z ^ (r : ℂ)` unless a branch theorem justifies the equality.

### Exit criteria

- Real eta powers are unambiguous and holomorphic.
- Exact `T` and `S` transformations are theorem-level facts.
- Evaluation at `i` fixes all constants.

## Milestone 9 — Generalised eta product `Φ_{κ,θ}`

### Goals

Formalise the paper's zero-free candidate and its exact two-generator automorphy.

### Definitions

```lean
def A (κ θ : ℝ) : ℝ := 24 * θ - 4 * κ
def B (κ θ : ℝ) : ℝ := 10 * κ - 48 * θ

noncomputable def phi (κ θ : ℝ) (z : UpperHalfPlane) : ℂ :=
  etaRealPow (A κ θ) z *
  etaRealPow (B κ θ) (2 • z) *
  etaRealPow (A κ θ) (4 • z)
```

### Arithmetic identities

Prove once and tag appropriately:

- `2*A + B = 2*κ`;
- `5*A + 2*B = 24*θ`;
- `A + B/2 = κ`;
- `A + B = 6*κ - 24*θ`.

### Theorem checklist

- holomorphy and nonvanishing on the upper half-plane;
- q-product expansion with leading term `q^θ` and constant coefficient `1`;
- exact `T` law;
- exact `W₄` law;
- consistency under `W₄²`;
- coefficient sequence definition and uniqueness.

### Exit criteria

- `phi κ θ` is a zero-free holomorphic function with exactly the paper's `T` and `W₄` laws.
- Its shifted q-series coefficients are available as a named sequence `phiCoeff κ θ` with coefficient zero equal to `1`.

## Milestone 10 — `Γ₀(4)`, projective automorphy, and logarithmic cocycles

### Goals

Upgrade the `T` and `W₄` laws to the projective `Γ₀(4)` law used in the coefficient and quotient arguments.

### Work package 10A: matrices and actions

Define and prove action formulas for

```lean
T     = !![1, 1; 0, 1]
U     = !![1, 0; -4, 1]
sigma = !![1, 0; 2, 1]
W4    -- as a positive-determinant real matrix or a dedicated involution
```

including `U = W₄ T W₄` at the Möbius-action level and

```lean
sigma * T * sigma⁻¹ = !![-1, 1; -4, 3]
```

projectively.

### Work package 10B: generation theorem

Prove one of the following equivalent results:

1. `Γ₀(4) / {±I}` is freely generated by the images of `T` and `U`;
2. every element of projective `Γ₀(4)` has a word in `T^{±1},U^{±1}`;
3. enough for this project: any function invariant under `T` and `U` is invariant under `Γ₀(4)`.

The paper obtains this by conjugating to `Γ(2)/{±I}`. Formalisation options:

- prove a Euclidean-algorithm reduction on matrix entries directly;
- formalise the conjugation and reuse/prove a presentation of `Γ(2)`;
- prove only the induction principle for invariant functions, avoiding a full free-group equivalence.

The third option is the minimum viable theorem and should be attempted first.

### Work package 10C: branch-coherent logarithmic lift

A strict logarithmic cocycle with `exp L_γ(z) = cz+d` cannot exist on the `SL(2, ℤ)` lift:
the central matrix `-I` fixes the upper half-plane and squares to `I`, so a strict cocycle would
force `L_{-I}=0`, contradicting `exp L_{-I}=-1`. Passing to `PSL(2, ℤ)` does not make the
displayed denominator well-defined because changing the lift changes its sign. Formalise this
obstruction as a no-go theorem, then use the correct central-extension-level object: a logarithm,
its exponential identity, a compensating unitary multiplier, and the transformation law bundled
together. Prove named composition and inversion laws in which logarithms add by

\[
L_{\gamma_1\gamma_2}(z)=L_{\gamma_1}(\gamma_2z)+L_{\gamma_2}(z)
\]

and multipliers multiply for the composed witnesses. This retains exact branch information without
asserting an impossible coherent `Classical.choice` selection. The generator multipliers satisfy
`χθ(T)=χθ(U)=e^{2πiθ}`, with the central compensator recorded explicitly.

### Work package 10D: full automorphy

Prove

\[
\Phi_{\kappa,\theta}(\gamma z)
=\chi_\theta(\gamma)e^{\kappa L_\gamma(z)}\Phi_{\kappa,\theta}(z)
\]

and

\[
|e^{\kappa L_\gamma(z)}|=|cz+d|^\kappa.
\]

### Exit criteria

- A `T,U`-invariant weight-zero function is provably `Γ₀(4)`-invariant.
- `phi` has a coherent real-weight automorphy law with a unitary multiplier.
- No expression such as `(-1)^κ` appears without an explicit logarithm.

## Milestone 11 — Cusps and the corrected cusp `1/2` expansion

### Goals

Formalise the three cusps and all local estimates used by existence and rigidity.

### Work package 11A: cusp representatives and widths

Prove for `Γ₀(4)`:

- representatives `∞`, `0`, `1/2`;
- widths `1`, `4`, `1`;
- `W₄` exchanges `∞` and `0`;
- `sigma` sends `∞` to `1/2`;
- `R ∘ sigma` is genuinely `1`-periodic whenever `R` is weight-zero `Γ₀(4)`-invariant.

It is acceptable to prove only the concrete facts used here instead of a complete general cusp classification.

### Work package 11B: infinity and zero

Prove:

\[
\Phi(z)=q^\theta H_\infty(q),\quad H_\infty(0)=1,
\]

and the width-4 normalisation at zero from the Fricke law.

### Work package 11C: cusp `1/2`

This is a release-blocking calculation. Prove the three exact eta identities under `sigma`, including the correct constants:

\[
\eta(\sigma z)=C_1(2z+1)^{1/2}\eta(z),
\]

\[
\eta(2\sigma z)=C_2(2z+1)^{1/2}\eta(2z),
\]

\[
\eta(4\sigma z)=C_3(2z+1)^{1/2}\eta(z+1/2),
\qquad |C_3|=2^{-1/2}.
\]

Then prove, with `s = κ/2 - 2θ`, that

\[
\Phi(\sigma z)
=C_{\kappa,\theta}(2z+1)^\kappa e^{2\pi i s z}
H_{1/2}(e^{2\pi iz}),
\]

where `H_{1/2}` is holomorphic, nonzero on the unit disk, and `H_{1/2}(0)=1`.

Finally prove the uniform asymptotic estimate for `x∈[0,1]`:

\[
|\Phi(\sigma(x+iY))|\asymp
Y^\kappa e^{-2\pi sY}.
\]

### Regression requirement

Add a theorem or test that explicitly states `‖C3‖ = 2⁻¹/²`. This protects the correction highlighted by the paper from being accidentally simplified to a unit-modulus constant.

### Exit criteria

- Normalised cusp orders are exactly `θ`, `θ`, and `κ/2-2θ`.
- Uniform upper and lower bounds at `1/2` are available in a form usable by asymptotic estimates.

## Milestone 12 — Polynomial coefficients and eta-product existence

### Goals

Show that `Φ_{κ,θ}` belongs to the shifted automorphic-series space when `s = κ/2 - 2θ ≥ 0`.

### Work package 12A: real-weight fundamental-domain bound

Formalise the paper's finite-index argument:

1. choose finite right-coset representatives of `Γ₀(4)` in `PSL₂(ℤ)`;
2. show each slash transform is bounded high in its corresponding cusp after removing the normalised fractional exponential;
3. use compactness on the lower part of the standard fundamental domain;
4. move an arbitrary `x+iy`, `0<y≤1`, into the domain;
5. prove
   \[
   \sup_{0≤x≤1}|h(x+iy)|\ll y^{-\kappa};
   \]
6. use horizontal-line Fourier inversion with `y=(n+1)^{-1}` to obtain polynomial coefficient growth.

Reuse mathlib's fundamental-domain and q-expansion coefficient integral lemmas wherever possible. Since the weight is real, some slash-factor estimates will be project-local.

### Work package 12B: existence theorem

Prove:

```lean
theorem phi_mem_automorphicSeries
    {κ θ : ℝ} (hκ0 : 0 < κ) (hκ2 : κ < 2)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hs : 0 ≤ κ / 2 - 2 * θ) :
    phiAutomorphicSeries κ θ := ...
```

At the cusp `1/2`, record that under the hypotheses

\[
0≤s<κ/2<1,
\]

so the fractional exponent is already normalised.

### Exit criteria

- `phiCoeff κ θ` has polynomial growth whenever `θ ≤ κ/4`.
- `phi` is a member of the positive-sign automorphic series space.
- The coefficient-zero theorem proves the generator is nonzero.

## Milestone 13 — Weight-zero quotient and rigidity

### Goals

Formalise the decisive theorem

\[
\mathcal A^\varepsilon_{\kappa,\theta}=
\begin{cases}
\mathbb C\Phi_{\kappa,\theta},&\varepsilon=1\text{ and }\theta≤\kappa/4,\\
0,&\text{otherwise},
\end{cases}
\]

for `0<κ<2`.

### Work package 13A: quotient and invariance

For `f` in the series space, define `R=f/phi`. Prove:

- holomorphy on the upper half-plane from nonvanishing of `phi`;
- `R(z+1)=R(z)`;
- `R(W₄z)=εR(z)`;
- `R(Uz)=R(z)`;
- full projective `Γ₀(4)` invariance.

### Work package 13B: cusps `∞` and `0`

At infinity, cancel the common `q^θ` factor and use the nonzero constant term of `H∞`. Transfer holomorphy/boundedness to zero with `W₄`.

### Work package 13C: cusp `1/2`

Let `H=R∘sigma`. Prove it is genuinely one-periodic. Two implementation routes are acceptable:

**Route A: Laurent/Fourier coefficients.** Define integer Fourier coefficients on a horizontal line and prove independence of height. Use

\[
|H(x+iY)|\ll Y^M e^{2\pi sY}
\]

and

\[
b_n=e^{2\pi nY}\int_0^1H(x+iY)e^{-2\pi inx}\,dx
\]

to kill every `n<0`, since `s<1`. If `s<0`, also kill `b_0`.

**Route B: isolated-singularity growth theorem.** Transfer `H` to a holomorphic function on the punctured disk by periodicity and prove a growth bound `O(‖q‖^{-s-δ})` with exponent strictly below one. Apply a removable-singularity theorem. This route may fit mathlib's analytic API better but must still prove vanishing at the cusp when `s<0`.

Choose the route requiring fewer new Laurent-series lemmas. Preserve the mathematical invariant: the first possible integral pole has order one, and `s<1` eliminates it.

### Work package 13D: package as a standard modular form

Construct

```lean
noncomputable def quotientModularForm :
    ModularForm (CongruenceSubgroup.Gamma0 4) 0 := ...
```

from:

- holomorphy on the upper half-plane;
- weight-zero `Γ₀(4)` invariance;
- boundedness at all cusps.

Invoke:

```lean
ModularForm.eq_const_of_weight_zero quotientModularForm
```

rather than constructing `X₀(4)` explicitly.

### Work package 13E: classify constants

- If `ε=-1`, `R∘W₄=-R` forces the constant to be zero.
- If `ε=1` but `s<0`, the cusp value at `1/2` is zero, so the constant is zero.
- If `ε=1` and `s≥0`, `f` is a scalar multiple of `phi`; existence was proved in Milestone 12.
- Include the endpoint `s=0` by proving the cusp value is finite and nonzero.

### Exit criteria

A theorem equivalent to the paper's generalized eta-product rigidity theorem is complete for `0<κ<2`, with no appeal to an unformalised compact modular curve.

## Milestone 14 — Explicit generators and sector classification

### Goals

Transfer rigidity through the correspondence and state the main theorem.

### Even generator

For `0<θ≤1/8`, define

\[
\mu_{\theta,+}=\sum c_n^{(1/2,\theta)}
(\delta_{r_n}+\delta_{-r_n}).
\]

Prove:

- polynomial growth;
- nonzero coefficient at `n=0`;
- Fourier eigenvalue `+1`;
- every `+1` eigenvector is a scalar multiple;
- the `-1` sector is zero for all `0<θ<1`.

### Odd generator

For `0<θ≤3/8`, define

\[
\mu_{\theta,-i}=\sum
\frac{c_n^{(3/2,\theta)}}{r_n}
(\delta_{r_n}-\delta_{-r_n}).
\]

Prove:

- division by `r_n` preserves polynomial growth;
- nonzero coefficient at `n=0`;
- Fourier eigenvalue `-i`;
- every `-i` eigenvector is a scalar multiple;
- the `+i` sector is zero for all `0<θ<1`.

### Main theorem

Assemble with the direct-sum decomposition. Provide:

1. `eq_span` and `eq_bot` sector theorems;
2. finite-dimensional instances;
3. exact `finrank` formulas;
4. total-space dimension formula;
5. an equivalence expressing every admissible atomic distribution as a unique sum of the surviving generators in each range.

### Exit criteria

- The complete classification compiles under the exact hypotheses `0<θ<1`.
- Both endpoints are included by theorem, not numerical simplification accidents.
- The odd sign is `-i` in the public theorem.

## Milestone 15 — Atomic Radon interface

### Goals

Connect the coefficient/distribution theorem back to the paper's measure terminology without forcing globally finite complex measures.

### Proposed project-specific structure

```lean
structure LocallyFiniteAtomicComplexMeasure where
  support : Set ℝ
  coeff : ℝ → ℂ
  support_countable : support.Countable
  coeff_eq_zero_off : ∀ x ∉ support, coeff x = 0
  finite_on_compact : ∀ K, IsCompact K →
    {x ∈ support | x ∈ K ∧ coeff x ≠ 0}.Finite
```

For the shifted-root case, a simpler indexed structure is preferable and can be shown equivalent to the general one.

Define:

- integration against compactly supported continuous functions as a finite sum;
- total variation as the positive measure `∑ ‖coeff x‖ • δ_x`;
- local finiteness of total variation;
- integration against Schwartz functions under polynomial growth;
- the associated tempered distribution;
- support containment.

### Equivalence theorem

Prove that every locally finite atomic complex Radon object supported in `Λθ` has unique positive/negative coefficient sequences. Under temperedness, those sequences have polynomial growth. Conversely, polynomial-growth sequences produce such an object.

### Exit criteria

- A theorem stated in measure-facing language is derived from the distribution classification.
- The construction handles Dirac combs with infinite global total variation.
- The word “Radon” is backed by local finiteness/regularity facts, not used as an informal label.

## Milestone 16 — Validation, documentation, and maintenance

### Required validation

1. **No axioms:** production modules contain no `sorry`, `admit`, or new axioms.
2. **Normalisation tests:** Gaussian formula, `𝓕²`, `𝓕⁴`, and the odd `-i` sign.
3. **Endpoint tests:** theorem elaborates at rational `θ=1/8`, `1/4`, and `3/8`.
4. **Zero/nonzero tests:** generator coefficient zero is exactly `1`.
5. **Cusp correction:** explicit theorem for `|C₃|=2⁻¹/²`.
6. **Import discipline:** public theorem imports do not depend on optional appendix files.
7. **API docs:** every public definition has a docstring; major theorems reference the corresponding paper section.
8. **Proof dependency document:** maintain a checked list linking each paper lemma to one or more Lean declarations.

### Documentation deliverables

- repository README with mathematical statement and build instructions;
- `docs/ci-cd-flow.md` describing the local Lean gate, owner approval, and merged-`main` server record;
- module-level documentation explaining branch choices for logarithms;
- a normalisation note comparing the paper's notation with mathlib;
- a generated declaration index for the main theorem chain;
- a contributor guide explaining which lemmas are intended for upstream mathlib.

### Maintenance policy

- pin mathlib in normal development;
- update it in dedicated dependency-update pull requests;
- rerun all sign and cusp regression tests on each update;
- avoid relying on deprecated theorem names in newly written modules.

## 9. Ordered theorem inventory

This inventory is the implementation checklist. Identifiers are roadmap labels, not final Lean names.

### Atomic and Fourier layer

- **A01** `shiftedRadius_sq`
- **A02** `shiftedRadius_strictMono`
- **A03** `shiftedRootSet_symmetric`
- **A04** `shiftedRootSet_inter_compact_finite`
- **A05** `shiftedRoot_gap_lower_bound`
- **A06** `polynomialGrowth_iff_bigO`
- **A07** `summable_atomic_pairing`
- **A08** `shiftedAtomicData_toTemperedDistribution`
- **A09** `shiftedAtomicData_toTemperedDistribution_injective`
- **A10** `dsupport_atomic_subset_shiftedRootSet`
- **A11** `atomic_tempered_implies_polynomialGrowth`
- **A12** `polynomialGrowth_implies_atomic_tempered`
- **A13** `fourier_sq_temperedDistribution`
- **A14** `fourier_fourth_temperedDistribution`
- **A15** `fourierSector_projector`
- **A16** `fourierSector_directSum`
- **A17** `fourierEigenvector_parity`

### Gaussian layer

- **G01** `gaussian_schwartz`
- **G02** `oddGaussian_schwartz`
- **G03** `gaussian_fourier`
- **G04** `oddGaussian_fourier`
- **G05** `gaussian_pairing_holomorphic`
- **G06** `oddGaussian_pairing_holomorphic`
- **G07** `even_gaussian_total`
- **G08** `odd_gaussian_total`

### Series correspondence

- **S01** `shiftedQSeries_normalConvergence`
- **S02** `shiftedQSeries_holomorphic`
- **S03** `shiftedQSeries_boundaryGrowth`
- **S04** `even_pairing_eq_two_mul_series`
- **S05** `odd_pairing_eq_two_mul_series`
- **S06** `evenSector_equiv_A_half`
- **S07** `oddSector_equiv_A_threeHalves`

### Eta and automorphy

- **E01** `etaLog_holomorphic`
- **E02** `exp_etaLog_eq_eta`
- **E03** `etaLog_add_one`
- **E04** `etaLog_neg_inv`
- **E05** `etaRealPow_holomorphic`
- **E06** `etaRealPow_add_one`
- **E07** `etaRealPow_neg_inv`
- **E08** `phi_holomorphic`
- **E09** `phi_ne_zero`
- **E10** `phi_qProduct`
- **E11** `phi_transform_T`
- **E12** `phi_transform_W4`

### Group and cusp layer

- **M01** `U_action_eq_W4_T_W4`
- **M02** `gamma0Four_generated_projectively_by_T_U`
- **M03** `no_strict_gamma0Four_log_cocycle` and witness-level `comp_logFactor`
- **M04** `phi_gamma0Four_automorphy`
- **M05** `gamma0Four_cusp_representatives`
- **M06** `gamma0Four_cusp_widths`
- **M07** `phi_at_infty`
- **M08** `phi_at_zero`
- **M09** `eta_sigma`
- **M10** `eta_two_sigma`
- **M11** `eta_four_sigma`
- **M12** `eta_four_sigma_constant_norm`
- **M13** `phi_at_cusp_half`
- **M14** `phi_cusp_half_asymptotic`
- **M15** `realWeight_coeff_polynomialGrowth`
- **M16** `phi_mem_positiveAutomorphicSeries`

### Rigidity and classification

- **R01** `quotient_T_invariant`
- **R02** `quotient_U_invariant`
- **R03** `quotient_gamma0Four_invariant`
- **R04** `quotient_holomorphic_at_infty`
- **R05** `quotient_holomorphic_at_zero`
- **R06** `quotient_sigma_periodic`
- **R07** `quotient_cusp_half_growth`
- **R08** `quotient_no_negative_modes`
- **R09** `quotient_zero_at_half_of_s_neg`
- **R10** `quotient_modularForm_weight_zero`
- **R11** `automorphicSeries_rigidity`
- **C01** `evenGenerator_fourier`
- **C02** `oddGenerator_fourier`
- **C03** `evenSector_eq_span_or_bot`
- **C04** `oddSector_eq_span_or_bot`
- **C05** `remainingSectors_eq_bot`
- **C06** `shiftedSquareRootClassification`
- **C07** `shiftedSquareRootDimensionFormula`
- **C08** `atomicRadonClassification`

Each declaration should link in its docstring to its dependencies from this list until the dependency graph is obvious from imports.

## 10. Risk register and mitigations

| Risk | Consequence | Mitigation / fallback | Gate |
|---|---|---|---|
| Fourier normalisation differs from the paper | Wrong eigenvalue or Fricke factor | Dedicated normalisation module and half-integer sign regression | M0 |
| Gaussian `SchwartzMap` infrastructure is larger than expected | Correspondence blocked | Upstream-friendly one-dimensional implementation first; use scalar-pairing regularity instead of full vector holomorphy if needed | M4 |
| Hermite density is absent | Converse correspondence blocked | Mandatory Laplace-transform spike; retain theorem API independent of proof route | M5 |
| Eta inversion law is difficult to establish exactly | All eta automorphy blocked | Compare direct eta proof, E2/log-derivative proof, and theta/Poisson route before committing | M8 |
| Real powers trigger branch ambiguities | Unsound or false transformation equations | Never use bare `(-1)^κ`; route every power through named holomorphic logarithms | M8–M10 |
| `Γ₀(4)` free presentation is expensive | Cannot promote `T,U` invariance | Prove only the invariant-function induction theorem by matrix reduction; full free-group equivalence optional | M10 |
| Cusp abstraction in mathlib does not fit `1/2` calculation | Quotient cannot be packaged as modular form | Prove concrete boundedness for all `γ` using three cusp representatives, then discharge standard modular-form cusp condition | M11–M13 |
| Laurent-series API is awkward | Removable singularity proof stalls | Use punctured-disk growth/removable singularity route instead of explicit Laurent objects | M13 |
| `ComplexMeasure` chosen too early | Dirac combs cannot be represented | Keep distribution/coefficient core; add project-specific locally finite atomic interface last | M2, M15 |
| Coefficient bound for real weight becomes too general | Scope expansion | Prove only for `Γ₀(4)`, three cusps, and `0<κ<2`; generalise after theorem works | M12 |
| Endpoint inequalities become brittle | `1/8` or `3/8` accidentally excluded | Keep `s≥0` and `s=0` lemmas explicit; rational normalisation tests | M13–M14 |
| Mathlib API changes during long implementation | Rework and broken builds | Exact pin; dependency updates only in isolated PRs | all |

## 11. Milestone acceptance matrix

The detailed milestone numbers above are historical work-package labels. The acceptance gates
below use the canonical `G0`--`G15` execution sequence from
[`docs/implementation-plan.md`](docs/implementation-plan.md).

| Gate | Deliverable | Required before moving on |
|---|---|---|
| G0 | Reproducible project, verification, and governance configuration | pinned dependencies; local hook; pull-request and merged-`main` workflows configured |
| G1 | Shifted-root geometry and polynomial growth | explicit gaps, compact finiteness, and shifted-growth closure |
| G2 | Atomic tempered distributions and growth equivalence | injective constructor; support, local action, and two-way growth theorem |
| G3 | Fourier ambient space and sector decomposition | `𝓕²`, `𝓕⁴`, four projectors, and parity equivalences |
| G4 | Bundled Gaussian analysis | exact even/odd transforms and parameter pairing holomorphy |
| G5 | Gaussian totality | even and odd Schwartz-topology separation theorems |
| G6 | Shifted series and measure--series equivalence | boundary growth and four sector equivalences with inverse proofs |
| G7 | Eta logarithm and real powers | exact branch-controlled `T` and `S` laws |
| G8 | Generalised eta product and level-4 automorphy | q-expansion, zero-free product, `T/U/W₄` laws, generation, and cocycle |
| G9 | Cusps and coefficient growth | all three orders, corrected `C₃` norm, polynomial coefficients, and existence |
| G10 | Weight-zero quotient rigidity | quotient modular form is constant; complete `A^ε` theorem |
| G11 | Generators and complete sector classification | explicit generators, all sectors, coordinates, endpoints, and dimensions |
| G12 | Locally finite atomic Radon interface | measure-facing classification and coefficient equivalence |
| G13 | Principal-theorem release audit | stable principal roots, focused checks, axiom audit, and recorded evidence |
| G14 | Independent theta-group valence | six-piece contour, exact orbit weights, unconditional valence consequences |
| G15 | Full-roadmap completion audit | both roots, docs, tests, axiom audits, canonical check, and external release evidence |

## 12. First implementation tranche

The first coding tranche was designed to stop after Gate G3 and one Gaussian spike. It contains:

1. project bootstrap and CI;
2. Fourier normalisation lemmas;
3. shifted-root geometry and gap estimate;
4. polynomial-growth predicate and summability toolkit;
5. atomic tempered-distribution constructor and injectivity;
6. growth equivalence;
7. Fourier sector projectors and parity;
8. a prototype one-dimensional complex Gaussian `SchwartzMap` with its intended API;
9. a written decision record comparing Hermite and Laplace routes for totality.

This tranche is intentionally foundational. It will reveal whether the chosen representation and Fourier convention fit mathlib before the eta/modular layer is built.

## 13. Optional second-phase formalisation: theta-group valence check

After the main theorem is complete, the appendix supplies an independent verification.

### Formalized ingredients

- theta group `Γ_ϑ = ⟨S,T²⟩` and its projective presentation `C₂ * ℤ`;
- explicit fundamental domain and area `π`;
- two cusp classes and the elliptic point `i` of order two;
- cusp-1 scaling and quasi-period multiplier;
- holomorphy at cusp 1 from polynomial coefficient growth;
- Petersson norm invariance for real weight and unitary multiplier;
- distributional Laplacian of `log ‖H‖`;
- a six-piece truncated theta contour, null-homology in a zero-confining upper-half-plane
  neighbourhood, and a boundary-tolerant generalized argument principle;
- orbifold contribution `ord_i(H)/2`;
- exact winding weights for strict, paired-boundary, exterior, and elliptic points;
- paired vertical, cusp, unit-arc, and ceiling principal-value evaluations;
- valence formula and unconditional dimension consequences.

### Value

This phase independently verifies:

- the thresholds `θ≤κ/4`;
- at-most-one-dimensionality of the positive-sign space;
- vanishing of the negative-sign space from the forced zero at `i`.

It should not be allowed to delay the principal quotient-rigidity proof.

## 14. Definition of done

The formalisation is complete when all of the following hold:

- [x] The repository builds from a clean checkout using pinned Lean and mathlib revisions.
- [x] A version-controlled pre-commit hook runs the canonical local Lean check and rejects failures before they are pushed.
- [ ] Every merge to `main` records the repository owner's explicit approval.
- [ ] GitHub Actions verifies the proposed merge at the current pull-request head and reruns the
      canonical check after the approved merge reaches `main`, retaining the merged server-side
      record.
- [x] The exact Fourier normalisation is documented and proved compatible with all constants used in the paper.
- [x] Polynomial-growth shifted atomic data is linearly and injectively represented as tempered distributions.
- [x] The four Fourier sectors decompose the full admissible space algebraically.
- [x] The even/odd Gaussian correspondence is proved in both directions.
- [x] Dedekind eta real powers and their exact transformation laws are formalised without branch ambiguity.
- [x] The eta product `Φ_{κ,θ}` has the paper's q-expansion, automorphy, and three cusp orders.
- [x] The corrected cusp-`1/2` constant has norm `2⁻¹/²` in Lean.
- [x] The real-weight coefficient bound and eta-product existence theorem are proved.
- [x] The quotient is constructed as a standard weight-zero modular form for `Γ₀(4)`.
- [x] Generalised eta-product rigidity is proved for `0<κ<2`.
- [x] The explicit even and odd generators have eigenvalues `1` and `-i` respectively.
- [x] All four sector classifications and the total dimension formula are proved, including endpoints.
- [x] A measure-facing locally finite atomic Radon formulation is derived.
- [x] Production code contains no `sorry`, `admit`, or additional axioms.
- [x] CI includes sign, endpoint, nonzero-generator, and cusp-constant regression checks.
- [x] Public modules and theorem names are documented and stable.

## 15. Source-to-Lean traceability

The main paper sections map to planned modules as follows:

| Paper section | Lean modules |
|---|---|
| Statement and classification | `Classification/Main.lean` |
| Fourier sectors and coefficient growth | `Atomic/TemperedGrowth.lean`, `Atomic/Sectors.lean` |
| Gaussian correspondence | `Gaussian/*`, `Series/MeasureSeriesCorrespondence.lean` |
| Real powers of eta and exact automorphy | `Eta/*`, `Modular/RealWeightAutomorphy.lean` |
| Cusps and polynomial coefficient growth | `Modular/Cusps.lean`, `CuspHalf.lean`, `EtaCoefficientGrowth.lean` |
| Automorphic quotient rigidity | `Modular/WeightZeroQuotient.lean`, `Rigidity.lean` |
| Explicit generators and sector classification | `Classification/Generators.lean`, `Classification/SectorTransfer.lean`, `Classification/Thresholds.lean`, `Classification/Main.lean`, `Classification/Coordinates.lean` |
| Atomic Radon formulation | `Atomic/Radon.lean`, `Atomic/RadonTempered.lean`, `Classification/Radon.lean` |
| Theta-group valence appendix | `Appendix/ThetaGroup.lean`, `Appendix/ThetaGeometry.lean`, `Appendix/ThetaFundamentalDomain.lean`, `Appendix/ThetaOrbifold.lean`, `Appendix/AreaNormalization.lean`, `Appendix/CuspOne.lean`, `Appendix/Valence.lean`, `Appendix/GreenValence.lean`, `Appendix/GlobalValence.lean`, `Appendix/CuspBoundary.lean`, `Appendix/GlobalDivisor.lean`, `Appendix/CompactifiedThetaDivisor.lean`, `Appendix/GreenStokesBridge.lean`, `Appendix/DistributionalLaplacian.lean`, `Appendix/RectangleArgumentPrinciple.lean`, `Appendix/AnalyticFactorization.lean`, `Appendix/UnitArc.lean`, `Appendix/CuspContour.lean`, `Appendix/ThetaArgumentPrinciple.lean`, `Appendix/ThetaBoundary.lean`, `Appendix/ThetaWinding.lean`, `Appendix/ThetaHalfWeights.lean`, `Appendix/ThetaOrbitMass.lean`, `Appendix/ThetaPVAssembly.lean`, `Appendix/ThetaValenceFormula.lean` |

The core proof should follow this traceability table closely enough that a reviewer can compare each Lean declaration with a labelled theorem or equation in the paper.

## 16. References for implementation

### Informal source

- *Crystalline Measures on Shifted Square-Root Sets* by Jamie Martin and Li Shen, supplied privately
  for the formalisation. The manuscript files are intentionally not part of the public repository;
  no arXiv identifier had been assigned at the time of this release audit.

### Current mathlib modules to inspect first

- `Mathlib.Analysis.Distribution.SchwartzSpace.Fourier`
- `Mathlib.Analysis.Distribution.TemperedDistribution`
- `Mathlib.Analysis.Distribution.Support`
- `Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform`
- `Mathlib.NumberTheory.ModularForms.DedekindEta`
- `Mathlib.NumberTheory.ModularForms.QExpansion`
- `Mathlib.NumberTheory.ModularForms.CongruenceSubgroups`
- `Mathlib.NumberTheory.ModularForms.Basic`
- `Mathlib.NumberTheory.ModularForms.Bounds`
- `Mathlib.NumberTheory.ModularForms.NormTrace`

### Specific current declarations worth reusing

- `SchwartzMap.fourierTransformCLM`
- `SchwartzMap.fourierTransformCLE`
- `fourierIntegral_gaussian`
- `fourier_gaussian_pi`
- `ModularForm.eta`
- `ModularForm.eta_ne_zero`
- `ModularForm.logDeriv_eta_eq_E2`
- `UpperHalfPlane.cuspFunction`
- `UpperHalfPlane.qExpansion_coeff_eq_intervalIntegral`
- `ModularForm.eq_const_of_weight_zero`

### Upstream issue to monitor

- `leanprover-community/mathlib4#33072`, “The Gaussian as a Schwartz function.”

---

The roadmap deliberately front-loads the representation, topology, and normalisation decisions. Once Gates G0–G5 are complete, the remaining proof follows the paper's mathematical architecture closely; before those gates, attempting the eta-product classification would create avoidable rework.
