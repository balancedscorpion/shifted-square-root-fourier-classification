#!/usr/bin/env bash

set -euo pipefail

project_root="$(git rev-parse --show-toplevel)"
cd "$project_root"

git config core.hooksPath .githooks
echo "Installed repository hooks from .githooks."
