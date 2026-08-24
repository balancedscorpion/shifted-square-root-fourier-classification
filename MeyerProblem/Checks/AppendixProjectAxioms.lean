import MeyerProblemAppendix
import Mathlib.Util.AssertNoSorry

/-!
# Optional-appendix axiom audit

This is the compiled-environment axiom audit for the separate `MeyerProblemAppendix` import graph.
It rejects transitive use of Lean's placeholder axiom and direct axioms declared by project modules,
while allowing foundational Lean and mathlib axioms.
-/

open Lean Elab Command

run_cmd do
  let projectPrefix := `MeyerProblem
  let allowedProjectAxioms : NameSet := {}
  let placeholderAxiom := Name.str .anonymous ("sor" ++ "ryAx")
  let mut sorryUsers : Array Name := #[]
  let mut unexpectedProjectAxioms : Array Name := #[]

  let env ← getEnv
  let forbiddenDependencies : Array Name := #[
    `MeyerProblem.Classification.shiftedSquareRootClassification,
    `MeyerProblem.Modular.automorphicSeries_rigidity
  ]
  for forbidden in forbiddenDependencies do
    if env.contains forbidden then
      throwError m!"Independent appendix unexpectedly imports principal theorem {forbidden}"
  for (declName, declInfo) in env.constants.toList do
    if projectPrefix.isPrefixOf declName then
      let axioms ← Lean.collectAxioms declName
      if axioms.contains placeholderAxiom then
        sorryUsers := sorryUsers.push declName
    let isProjectDeclaration :=
      match env.getModuleFor? declName with
      | some moduleName => projectPrefix.isPrefixOf moduleName
      | none => true
    if isProjectDeclaration then
      match declInfo with
      | .axiomInfo _ =>
        unless allowedProjectAxioms.contains declName do
          unexpectedProjectAxioms := unexpectedProjectAxioms.push declName
      | _ => pure ()

  unless sorryUsers.isEmpty && unexpectedProjectAxioms.isEmpty do
    let sorryList :=
      String.intercalate ", " ((sorryUsers.qsort Name.lt).toList.map Name.toString)
    let axiomList :=
      String.intercalate ", "
        ((unexpectedProjectAxioms.qsort Name.lt).toList.map Name.toString)
    throwError m!"MeyerProblem appendix axiom audit failed.\n\
      Declarations transitively using the placeholder axiom: [{sorryList}]\n\
      Unexpected project axiom declarations: [{axiomList}]"
