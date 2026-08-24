# CI/CD flow

This repository defines the same verification locally and in GitHub Actions. Once the settings in
section 4 are applied, the local pre-commit hook is the compilation gate before push, the
pull-request workflow verifies the proposed merge, and the `main` push workflow retains a durable
post-merge server record. The verification log records whether those external settings and runs
actually exist; this policy document does not itself prove that they do.

```mermaid
flowchart LR
  A["Develop on a topic branch"] --> B["Pre-commit hook: compile and test Lean locally"]
  B -->|pass| C["Commit and push"]
  B -->|fail| A
  C --> D["Open or update pull request"]
  D --> E["GitHub Actions tests the proposed merge"]
  E -->|fail| A
  E -->|pass| F["Repository owner reviews the exact head and explicitly approves merge"]
  F --> G["Merge to main"]
  G --> H["GitHub Actions tests the merged revision"]
  H -->|pass| I["Durable server record of completion"]
  H -->|fail| J["Main is red: repair through a new approved pull request"]
```

## 1. Local Lean gate

The repository provides one canonical local check script and a version-controlled pre-commit hook
that invokes it. The script:

- compiles the principal and separately isolated optional-appendix public/test roots with
  `lake build`;
- runs every configured Lean regression, the compiled-environment axiom audit, and the public
  documentation linter;
- checks that every production and check module is reachable from its designated import root;
- scans production sources for placeholders, added axioms, and unsafe declarations; and
- returns a nonzero status if any check fails.

Before invoking that script, the hook requires the working tree to match the staged index and
rejects untracked files, including files hidden by a user-level Git ignore; only the generated
`.lake` dependency/build tree is exempt. Therefore an unstaged repair or an untracked imported
module cannot make a broken staged commit appear to pass: the project tree compiled by Lean is
exactly the tree the commit will record.

Developers must configure Git to use the repository's hook directory after cloning. The pre-commit hook rejects a commit unless the canonical check passes, so only a locally verified commit may be pushed. Bypassing it with `--no-verify` is outside the normal workflow; after an emergency bypass, the same check must be run manually before any push.

The hook and the documented manual command must call the same script. This avoids having a different definition of “passes” for interactive work and commits.

## 2. Required owner approval and merge gate

All changes to `main` must go through a pull request. Repository settings must disable direct
pushes and automatic merges to `main`. Before merging, the repository owner must:

1. review the final diff;
2. confirm that the canonical local check passed on the exact head commit; and
3. record an explicit owner sign-off on the pull request before manually merging it.

For an owner-authored pull request, the sign-off is a documented procedural gate, for example a checked `Owner approval` item in the pull-request template or an `Owner approval: APPROVED` comment. [GitHub does not allow a pull-request author to submit an approving review on their own pull request](https://docs.github.com/en/pull-requests/how-tos/review-pull-requests/approving-a-pull-request-with-required-reviews), so a branch rule requiring one approving review cannot represent self-approval. If another contributor authors the pull request, a required owner or `CODEOWNERS` review may enforce the same gate directly.

## 3. Required pre-merge and merged-main GitHub Actions records

The checked-in workflow runs the canonical check for pull requests targeting `main`, for pushes
to `main`, and on explicit manual dispatch. Its checked-in trigger is equivalent to:

```yaml
on:
  pull_request:
    branches:
      - main
  push:
    branches:
      - main
  workflow_dispatch:
```

The pull-request event is the server-side pre-merge check. Once `main` is protected, configure its
`Verify Lean formalisation` job as required before merge. The branch-filtered push trigger then
records the exact approved merge commit. Both events call the same canonical script through the
[branch-filtered trigger](https://docs.github.com/en/actions/how-tos/write-workflows/choose-when-workflows-run/trigger-a-workflow)
configuration. Manual dispatch is available for diagnosis and does not substitute for either the
PR check or the final merged-SHA run. Do not add ordinary topic-branch `push` or scheduled triggers.

GitHub retains each run's logs, conclusion, commit SHA, and timestamp. If the merged-main run fails,
treat `main` as red and restore it through a new locally verified, server-checked, owner-approved
pull request or a reviewed revert.

GitHub recognizes commit-message and commit-trailer directives that skip `push` workflows. Do not
merge a commit containing `[skip ci]`, `[ci skip]`, `[no ci]`, `[skip actions]`, `[actions skip]`, or
`skip-checks: true`. The owner must confirm that a successful run actually exists for the merged
SHA; a matching workflow file without a run is not completion evidence. See GitHub's
[workflow-skipping documentation](https://docs.github.com/en/actions/how-tos/manage-workflow-runs/skip-workflow-runs).

## 4. Required repository configuration

- Protect `main` and require changes through pull requests.
- Enable GitHub's “Do not allow bypassing the above settings” option (including for repository
  administrators), so the owner cannot bypass the pull-request path with a direct push.
- Disable direct pushes, force pushes, deletion, and automatic merging to `main`.
- Restrict merge authority to the repository owner.
- Require the `Verify Lean formalisation` pull-request check before merge.
- Add an owner-approval field to the pull-request template.
- Forbid Actions-skip annotations on commits merged to `main`; enforce this with commit metadata
  restrictions where the repository plan supports them.
- Install the version-controlled pre-commit hook during project setup.
- Configure the workflow for pull requests into `main`, manual diagnosis, and pushes to `main`.

This split is intentional: the pre-commit hook tests the exact local commit, the PR workflow tests
the proposed merge, owner approval controls the transition to `main`, and the push workflow records
the merged commit on the server.
