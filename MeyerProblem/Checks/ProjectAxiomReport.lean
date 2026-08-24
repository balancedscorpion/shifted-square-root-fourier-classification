import MeyerProblem
import Batteries.Tactic.Lint.Basic

/-!
# Principal theorem axiom report

This module emits a deterministic theorem-by-theorem axiom report for the public principal
`MeyerProblem` import graph.  It includes declarations introduced by project modules reachable
from `MeyerProblem`, and excludes private names, compiler-generated declarations, implementation
details, and check modules.  Each row lists one public theorem followed by its complete transitive
set of axioms, including Lean and mathlib's standard foundational axioms.

Both theorem names and the axiom names on every row are sorted.  An empty theorem surface is an
error, as it would indicate that the report's selection rule no longer describes the project.
-/

open Lean Elab Command

run_cmd do
  let declarationPrefix := `MeyerProblem
  let modulePrefix := `MeyerProblem
  let checksPrefix := `MeyerProblem.Checks
  let env ← getEnv
  let mut report : Array (Name × Array Name) := #[]

  for (declarationName, declarationInfo) in env.constants.toList do
    let isTheorem :=
      match declarationInfo with
      | .thmInfo _ => true
      | _ => false
    let isProjectModule :=
      match env.getModuleFor? declarationName with
      | some moduleName =>
          modulePrefix.isPrefixOf moduleName && !checksPrefix.isPrefixOf moduleName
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
    if isTheorem && isProjectModule && isPublicSurface then
      let axioms ← Lean.collectAxioms declarationName
      let sortedAxioms := axioms.toList.toArray.qsort Name.lt
      report := report.push (declarationName, sortedAxioms)

  if report.isEmpty then
    throwError "Principal theorem axiom report selected no declarations"

  let sortedReport := report.qsort fun left right => Name.lt left.1 right.1
  let lines := sortedReport.toList.map fun (declarationName, axioms) =>
    let renderedAxioms :=
      String.intercalate ", " (axioms.toList.map Name.toString)
    s!"{declarationName}: [{renderedAxioms}]"
  logInfo m!"Principal theorem axiom report ({sortedReport.size} declarations):\n\
    {String.intercalate "\n" lines}"
