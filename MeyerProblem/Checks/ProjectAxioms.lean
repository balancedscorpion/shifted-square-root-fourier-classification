import MeyerProblem
import Mathlib.Util.AssertNoSorry

/-!
# Whole-project axiom audit

This module performs an environment-level check over the public `MeyerProblem` import graph.  It is
intended to be imported after `MeyerProblem` by the test root, so that compiling the test target
checks every project declaration currently reachable from that root.

For each declaration whose name is `MeyerProblem` or lies below that namespace, the audit:

* uses `Lean.collectAxioms` to reject every transitive dependency on Lean's placeholder axiom; and
* rejects direct project axiom declarations.

Foundational axioms supplied by Lean and mathlib, including `propext`, `Classical.choice`, and
`Quot.sound`, are deliberately allowed.  They can occur in the transitive axiom set of a project
theorem, but they are not declarations made by a `MeyerProblem` module.
-/

open Lean Elab Command

run_cmd do
  let projectPrefix := `MeyerProblem
  -- This set is intentionally empty.  If the formalisation ever genuinely needs a project axiom,
  -- adding it here must be an explicit, reviewable policy change.
  let allowedProjectAxioms : NameSet := {}
  let placeholderAxiom := Name.str .anonymous ("sor" ++ "ryAx")
  let mut sorryUsers : Array Name := #[]
  let mut unexpectedProjectAxioms : Array Name := #[]

  let env ← getEnv
  for (declName, declInfo) in env.constants.toList do
    if projectPrefix.isPrefixOf declName then
      let axioms ← Lean.collectAxioms declName
      if axioms.contains placeholderAxiom then
        sorryUsers := sorryUsers.push declName
    let isProjectDeclaration :=
      match env.getModuleFor? declName with
      | some moduleName => projectPrefix.isPrefixOf moduleName
      -- Declarations made earlier in this audit module have not yet been assigned an imported
      -- module index.  Treating them as project declarations prevents a local axiom from escaping
      -- the check merely because the audit is running during elaboration.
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
    throwError m!"MeyerProblem axiom audit failed.\n\
      Declarations transitively using the placeholder axiom: [{sorryList}]\n\
      Unexpected project axiom declarations: [{axiomList}]"
