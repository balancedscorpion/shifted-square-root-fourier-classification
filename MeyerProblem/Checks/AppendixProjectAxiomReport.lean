import MeyerProblemAppendix
import Batteries.Tactic.Lint.Basic

/-!
# Independent appendix theorem axiom report

This module emits a deterministic theorem-by-theorem axiom report for the public
`MeyerProblem.Appendix` surface reachable from the independent `MeyerProblemAppendix` root.  It
excludes private names, compiler-generated declarations, implementation details, and check
modules.  Each row lists one public theorem followed by its complete transitive axiom set,
including Lean and mathlib's standard foundational axioms.

Both theorem names and the axiom names on every row are sorted.  The principal classification and
rigidity declarations must remain absent, and an empty theorem surface is an error.
-/

open Lean Elab Command

run_cmd do
  let declarationPrefix := `MeyerProblem.Appendix
  let modulePrefix := `MeyerProblem.Appendix
  let env ← getEnv
  let forbiddenDependencies : Array Name := #[
    `MeyerProblem.Classification.shiftedSquareRootClassification,
    `MeyerProblem.Modular.automorphicSeries_rigidity
  ]
  for forbidden in forbiddenDependencies do
    if env.contains forbidden then
      throwError m!"Independent appendix axiom report found principal declaration {forbidden}"

  let mut report : Array (Name × Array Name) := #[]
  for (declarationName, declarationInfo) in env.constants.toList do
    let isTheorem :=
      match declarationInfo with
      | .thmInfo _ => true
      | _ => false
    let isAppendixModule :=
      match env.getModuleFor? declarationName with
      | some moduleName => modulePrefix.isPrefixOf moduleName
      | none => false
    let hasGeneratedSuffix :=
      match declarationName with
      | .str _ suffix => suffix.endsWith "_ctorIdx"
      | _ => false
    let isPublicSurface :=
      declarationPrefix.isPrefixOf declarationName &&
        !isPrivateName declarationName &&
        !declarationName.isInternalDetail &&
        !env.isAutoDecl declarationName &&
        !hasGeneratedSuffix
    if isTheorem && isAppendixModule && isPublicSurface then
      let axioms ← Lean.collectAxioms declarationName
      let sortedAxioms := axioms.toList.toArray.qsort Name.lt
      report := report.push (declarationName, sortedAxioms)

  if report.isEmpty then
    throwError "Independent appendix theorem axiom report selected no declarations"

  let sortedReport := report.qsort fun left right => Name.lt left.1 right.1
  let lines := sortedReport.toList.map fun (declarationName, axioms) =>
    let renderedAxioms :=
      String.intercalate ", " (axioms.toList.map Name.toString)
    s!"{declarationName}: [{renderedAxioms}]"
  logInfo m!"Independent appendix theorem axiom report ({sortedReport.size} declarations):\n\
    {String.intercalate "\n" lines}"
