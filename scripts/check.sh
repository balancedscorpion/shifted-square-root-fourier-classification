#!/usr/bin/env bash

set -euo pipefail

project_root="$(git rev-parse --show-toplevel)"
cd "$project_root"

for required_command in rg lake; do
  if ! command -v "$required_command" >/dev/null 2>&1; then
    echo "Required command not found: $required_command" >&2
    exit 1
  fi
done

git diff --check

if rg --line-number '[[:blank:]]+$' \
  --glob '*.lean' --glob '*.md' --glob '*.toml' --glob '*.yml' --glob '*.yaml' \
  --glob '*.json' --glob '*.sh' --glob 'lean-toolchain' --glob '.gitignore' \
  README.md CONTRIBUTING.md LEAN_FORMALISATION_ROADMAP.md \
  Challenge.lean Solution.lean formalization.yaml comparator.json \
  MeyerProblem.lean MeyerProblemTests.lean MeyerProblemAppendix.lean \
  MeyerProblemAppendixTests.lean MeyerProblem docs .github .githooks scripts \
  lakefile.toml lean-toolchain .gitignore
then
  echo "Trailing whitespace found in project source or documentation." >&2
  exit 1
fi

if rg --line-number --glob '*.lean' \
  '(^|[^[:alnum:]_])(sorry|sorryAx|admit)([^[:alnum:]_]|$)|^[[:space:]]*((@\[[^]]+\]|private|protected|noncomputable)[[:space:]]+)*(axiom[[:space:]]|(unsafe|partial)[[:space:]]+(def|instance|abbrev|theorem|opaque)[[:space:]])' \
  MeyerProblem.lean MeyerProblemTests.lean MeyerProblemAppendix.lean \
  MeyerProblemAppendixTests.lean MeyerProblem Solution.lean
then
  echo "Forbidden placeholder or unsafe declaration found in production Lean source." >&2
  exit 1
fi

missing_import=0
while IFS= read -r source_path; do
  module_name="${source_path%.lean}"
  module_name="${module_name//\//.}"
  if [[ "$module_name" == MeyerProblem.Appendix.* ]]; then
    import_root="MeyerProblemAppendix.lean"
  elif [[ "$module_name" == MeyerProblem.Checks.Appendix* ]]; then
    import_root="MeyerProblemAppendixTests.lean"
  elif [[ "$module_name" == MeyerProblem.Checks.* ]]; then
    import_root="MeyerProblemTests.lean"
  else
    import_root="MeyerProblem.lean"
  fi
  if ! rg --fixed-strings --line-regexp --quiet "import $module_name" "$import_root"; then
    echo "$source_path is not imported directly by $import_root." >&2
    missing_import=1
  fi
done < <(rg --files MeyerProblem --glob '*.lean' | sort)

if [[ "$missing_import" -ne 0 ]]; then
  echo "Public/test import coverage is incomplete." >&2
  exit 1
fi

lake build MeyerProblem MeyerProblemTests MeyerProblemAppendix MeyerProblemAppendixTests \
  Challenge Solution

./scripts/check-declaration-index.sh
