#!/usr/bin/env bash

set -euo pipefail

project_root="$(git rev-parse --show-toplevel)"
cd "$project_root"

index_path="docs/declaration-index.md"
principal_root="MeyerProblem.lean"
appendix_root="MeyerProblemAppendix.lean"

for required_path in "$index_path" "$principal_root" "$appendix_root"; do
  if [[ ! -f "$required_path" ]]; then
    echo "Declaration-index input not found: $required_path" >&2
    exit 1
  fi
done

temporary_directory="$(mktemp -d)"
trap 'rm -rf -- "$temporary_directory"' EXIT

principal_imports="$temporary_directory/principal-imports.txt"
appendix_imports="$temporary_directory/appendix-imports.txt"
principal_index_modules="$temporary_directory/principal-index-modules.txt"
appendix_index_modules="$temporary_directory/appendix-index-modules.txt"
documented_entries="$temporary_directory/documented-entries.tsv"
public_declarations="$temporary_directory/public-declarations.txt"
candidate_matches="$temporary_directory/candidate-matches.txt"

sed -n 's/^import \(MeyerProblem\..*\)$/\1/p' "$principal_root" | sort -u \
  > "$principal_imports"
sed -n 's/^import \(MeyerProblem\.Appendix\..*\)$/\1/p' "$appendix_root" | sort -u \
  > "$appendix_imports"

sed -n 's/^| `\(MeyerProblem\.[^`]*\)` |.*$/\1/p' "$index_path" \
  | rg -v '^MeyerProblem\.Appendix\.' | sort -u > "$principal_index_modules"
sed -n 's/^| `\(MeyerProblem\.Appendix\.[^`]*\)` |.*$/\1/p' "$index_path" \
  | sort -u > "$appendix_index_modules"

module_mismatch=0
if ! cmp -s "$principal_imports" "$principal_index_modules"; then
  echo "Principal declaration-index modules differ from imports in $principal_root:" >&2
  comm -3 "$principal_imports" "$principal_index_modules" >&2
  module_mismatch=1
fi
if ! cmp -s "$appendix_imports" "$appendix_index_modules"; then
  echo "Appendix declaration-index modules differ from imports in $appendix_root:" >&2
  comm -3 "$appendix_imports" "$appendix_index_modules" >&2
  module_mismatch=1
fi
if [[ "$module_mismatch" -ne 0 ]]; then
  echo "Regenerate the declaration-index module rows from the aggregate roots." >&2
  exit 1
fi

./scripts/generate-declaration-inventory.sh --check

awk '
  /^## `MeyerProblem\./ {
    module_name = $0
    sub(/^## `/, "", module_name)
    sub(/`$/, "", module_name)
    next
  }
  /^- `/ {
    declaration_name = $0
    sub(/^- `/, "", declaration_name)
    sub(/`$/, "", declaration_name)
    print module_name "\t" declaration_name
  }
' docs/generated-declaration-inventory.md > "$public_declarations"
if [[ ! -s "$public_declarations" ]]; then
  echo "The generated declaration inventory contains no public declarations." >&2
  exit 1
fi

: > "$documented_entries"
resolution_failure=0
while IFS= read -r table_row; do
  module_name="${table_row#| \`}"
  module_name="${module_name%%\`*}"
  entry_cell="${table_row#*|}"
  entry_cell="${entry_cell#*|}"
  entry_cell="${entry_cell%%|*}"

  if [[ "$entry_cell" == *"no project declarations"* ]]; then
    continue
  fi

  if [[ "$module_name" == MeyerProblem.Appendix.* ]]; then
    base_namespace="MeyerProblem.Appendix"
  else
    base_namespace="MeyerProblem"
  fi
  current_namespace="$base_namespace"

  while IFS= read -r quoted_name; do
    declaration_name="${quoted_name#\`}"
    declaration_name="${declaration_name%\`}"

    if [[ "$declaration_name" == MeyerProblem.* ]]; then
      preferred_name="$declaration_name"
    elif [[ "$declaration_name" == *.* ]]; then
      preferred_name="$base_namespace.$declaration_name"
    else
      preferred_name="$current_namespace.$declaration_name"
    fi

    awk -F '\t' -v preferred_name="$preferred_name" \
      '$2 == preferred_name { print }' "$public_declarations" > "$candidate_matches"
    candidate_count="$(wc -l < "$candidate_matches" | tr -d ' ')"
    if [[ "$candidate_count" -eq 0 ]]; then
      awk -F '\t' -v suffix=".$declaration_name" \
        'length($2) >= length(suffix) && substr($2, length($2) - length(suffix) + 1) == suffix' \
        "$public_declarations" > "$candidate_matches"
      candidate_count="$(wc -l < "$candidate_matches" | tr -d ' ')"
    fi

    if [[ "$candidate_count" -eq 1 ]]; then
      resolved_module="$(cut -f 1 "$candidate_matches")"
      resolved_name="$(cut -f 2 "$candidate_matches")"
    elif [[ "$candidate_count" -eq 0 ]]; then
      echo "$module_name: \`$declaration_name\` does not resolve in the generated inventory." >&2
      resolution_failure=1
      continue
    else
      echo "$module_name: \`$declaration_name\` is ambiguous in the generated inventory:" >&2
      sed 's/^/  /' "$candidate_matches" >&2
      resolution_failure=1
      continue
    fi

    if [[ "$resolved_module" != "$module_name" ]]; then
      echo "$module_name: \`$declaration_name\` resolves to $resolved_name in $resolved_module." >&2
      resolution_failure=1
      continue
    fi

    current_namespace="${resolved_name%.*}"
    printf '%s\t%s\t%s\n' \
      "$module_name" "$declaration_name" "$resolved_name" >> "$documented_entries"
  done < <(printf '%s\n' "$entry_cell" | rg --only-matching '`[A-Za-z_][A-Za-z0-9_.]*`' || true)
done < <(rg '^\| `MeyerProblem\.[^`]+` \|' "$index_path")

if [[ "$resolution_failure" -ne 0 ]]; then
  echo "Stable entry points in $index_path are stale or ambiguous." >&2
  exit 1
fi

if [[ ! -s "$documented_entries" ]]; then
  echo "The declaration index contains no machine-checkable stable entry points." >&2
  exit 1
fi

# A declaration can be mentioned once as an entry point and again in explanatory prose within the
# same table cell.  Treat those identical references as one environment query.
sort -u "$documented_entries" -o "$documented_entries"

principal_module_count="$(wc -l < "$principal_imports" | tr -d ' ')"
appendix_module_count="$(wc -l < "$appendix_imports" | tr -d ' ')"
declaration_count="$(wc -l < "$documented_entries" | tr -d ' ')"
printf 'Declaration index is current: %s principal modules, %s appendix modules, %s stable entry points.\n' \
  "$principal_module_count" "$appendix_module_count" "$declaration_count"
