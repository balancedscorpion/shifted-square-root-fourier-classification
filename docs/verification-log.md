# Verification log

This public log records checks that apply to the release snapshot. Historical branch names,
predecessor-repository commit identifiers, account identifiers, and obsolete hosting state are
intentionally omitted because this directory will receive new Git history before publication.

| Date | Scope | Command or method | Result |
|---|---|---|---|
| 2026-08-24 | Complete Lean regression | `./scripts/check.sh` with Lean `4.34.0-rc1`, mathlib `4fae4090fac768a5f28c40290d3b3b80a1365c1a`, and Tau Ceti `36f8a7047e634cf083429450d7686be0daae7114` | Pass: all 3,762 jobs completed; both compiled-environment axiom audits passed; the 2,215-declaration generated inventory was current; and the declaration index covered 53 principal modules, 25 appendix modules, and 398 stable entry points. The two expected `Challenge.lean` Comparator placeholders were the only `sorry` warnings. |
| 2026-08-24 | Palomar statement/proof comparison | Comparator `v0.1.0` functional macOS preflight with `comparator.json`, Lean's default kernel, and the local development-only fake Landrun wrapper | Pass: both selected `MeyerProblem.Palomar` declarations matched, used only the three permitted axioms, and were accepted by the Lean kernel. This checks wiring only; it is not confinement evidence or a substitute for Palomar's authoritative Comparator and NanoDa run. |
| 2026-08-24 | Structured metadata and configuration | Pinned upstream `formalization.yaml` v0.4 schema via `check-jsonschema 0.38.0`; JSON parsing with `jq`; TOML parsing with Python `tomllib`; current PalomarSubmission pure contract validators | Pass: source-based metadata, Comparator configuration, licence shape, toolchain, preserveability rules, and all ten pinned public-GitHub manifest packages were accepted. Full repository preparation remains workflow-only. |
| 2026-08-24 | Secret and private-data audit | Checksum-verified Gitleaks `8.30.1` over the legacy reachable Git history and the tracked source snapshot, plus targeted scans for credentials, email addresses, private filesystem paths, suspicious filenames, binary metadata, symlinks, submodules, and Git LFS | Pass: Gitleaks reported zero findings and the tracked release files contained no private credentials, contact details, machine paths, or binary artifacts. |

The Comparator preflight above occurred after local compilation and used a non-confining development
wrapper. Palomar must still verify the final public commit in its clean Linux environment, with its
protected configuration, network isolation, Lean kernel, and NanoDa replay.

After initializing the new public repository, run the following on the exact initial commit:

```sh
lake exe cache get
./scripts/check.sh
```

Then validate `formalization.yaml` against the pinned v0.4 schema, submit the repository's full
40-character commit SHA and `comparator.json`, and retain Palomar's authoritative mechanical report.
