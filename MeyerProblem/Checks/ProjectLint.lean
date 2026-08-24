import MeyerProblem

/-!
# Public documentation lint

Run mathlib's fast documentation linter over every declaration in the `MeyerProblem` package.
The silent form fails elaboration on a regression while producing no output on success.
-/

#lint-* only docBlame in MeyerProblem
