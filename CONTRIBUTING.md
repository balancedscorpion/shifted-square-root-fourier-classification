# Contributing

This project treats the local Lean build and pull-request GitHub Actions run as pre-merge
verification gates, with the `main`-branch Actions run retained as the post-merge server record. See
[`docs/ci-cd-flow.md`](docs/ci-cd-flow.md) for the complete policy.

## Set up a checkout

The repository pins Lean and mathlib in `lean-toolchain`, `lakefile.toml`, and
`lake-manifest.json`. From the repository root:

```sh
brew install elan-init ripgrep         # macOS, if Elan or ripgrep is not installed
elan toolchain install leanprover/lean4:v4.34.0-rc1
lake exe cache get
./scripts/install-hooks.sh
./scripts/check.sh
```

The committed `lake-manifest.json` fixes the dependency graph used by these commands. Run
`lake update` only for an intentional dependency/manifest update, then review and commit the
resulting manifest before using the checkout as exact-snapshot evidence.

`./scripts/install-hooks.sh` sets this checkout's `core.hooksPath` to `.githooks`. The
version-controlled pre-commit hook first rejects unstaged tracked changes and every untracked file,
including globally ignored files outside the generated `.lake` tree, then runs
`./scripts/check.sh`. Consequently, the checked project tree is the exact tree represented by the
staged index, and the commit is rejected if the canonical check fails. Confirm the installation
with:

```sh
git config --get core.hooksPath
```

The expected output is `.githooks`.

## Work on a change

1. Create a topic branch; do not develop directly on `main`.
2. Keep imports narrow and acyclic. Production modules belong under `MeyerProblem/`; regression
   elaboration checks belong under `MeyerProblem/Checks/` and are imported by
   `MeyerProblemTests.lean`. Optional appendix modules are isolated behind
   `MeyerProblemAppendix.lean` and their checks behind `MeyerProblemAppendixTests.lean`; the
   principal roots must not import them.
3. Run the edited module directly while iterating:

   ```sh
   lake env lean MeyerProblem/Path/To/ChangedModule.lean
   ```

4. Add or update a theorem-level regression for changes involving Fourier signs, endpoint
   inequalities, generator nonvanishing, eta branches, or cusp constants.
5. Run the canonical check before committing:

   ```sh
   ./scripts/check.sh
   ```

The canonical script checks whitespace and import coverage, rejects project-source placeholders
and unsafe declarations, runs the compiled-environment axiom and public-documentation linters, and
builds the principal and optional-appendix public/test roots. Do not use `--no-verify` in the normal workflow.
If an emergency bypass is unavoidable, run the canonical check manually on the exact commit before
pushing it.

## Pull requests and merges

All changes to `main` go through a pull request. Before merging, the repository owner reviews the
final diff, verifies that `./scripts/check.sh` passed on the exact head commit, and records the
owner-approval item in the pull-request template. GitHub does not permit an author to submit an
approving review on their own pull request, so an owner-authored change uses the explicit owner
sign-off field and the owner's manual merge action as the self-approval record.

The verification workflow runs for pull requests targeting `main`, can be started manually for
diagnosis, and reruns after a merge through its `push` trigger restricted to `main`. It never runs
for an ordinary topic-branch push. The pull-request run verifies the proposed merge before owner
approval; the post-merge run retains the final `main` SHA, conclusion, logs, and timestamp. Neither
server run replaces the local pre-commit gate.

Do not put an Actions-skip directive such as `[skip ci]` or `skip-checks: true` in a commit that
will be merged. The owner must verify that a successful workflow run exists for the resulting
`main` SHA before recording release completion.

Repository settings must separately protect `main`, disable direct and force pushes, require pull
requests, and enable GitHub's “Do not allow bypassing the above settings” option for administrators.
The presence of workflow or policy files alone does not prove that those external settings are
enabled.

## Proof and documentation policy

- Do not add `sorry`, `admit`, project axioms, or `unsafe` declarations to production Lean code.
- Keep experimental proofs in an unimported `Spikes/` file and remove or promote them before the
  corresponding roadmap gate closes.
- Document branch and normalization choices explicitly; use
  [`docs/normalization-and-branches.md`](docs/normalization-and-branches.md) as the convention lock.
- Update [`docs/proof-dependency-map.md`](docs/proof-dependency-map.md) when a roadmap theorem is
  renamed, split, or moved.
- Update [`docs/declaration-index.md`](docs/declaration-index.md) when the stable public entry-point
  API changes.
- Record only successful full canonical checks in `docs/verification-log.md`; do not infer a
  clean-checkout or GitHub result from a local incremental build.

## Candidates for upstream mathlib

General-purpose results should be proved locally against a real project consumer before an
upstream proposal. The current candidates are:

- one-dimensional complex Gaussians bundled as `SchwartzMap`, followed by suitable
  positive-definite generalizations;
- bundled Gaussian Fourier-transform formulas;
- reusable parameter differentiability or holomorphy results for Schwartz maps;
- exact Dedekind eta `T` and `S` transformation laws with an explicit logarithm branch; and
- generic polynomially weighted Dirac-sum constructions for tempered distributions.

The generalized eta product `Phi_(kappa,theta)`, shifted-root coefficient containers, level-four
cusp calculations, and the corrected cusp-`1/2` constant are project-specific and should remain
here unless a clean independent generalization emerges.
