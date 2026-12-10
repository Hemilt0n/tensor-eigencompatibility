import LinearCompatibility
import MainTheorem
import Lean.Util.CollectAxioms

/-! Check transitive axiom dependencies of the project's declarations in the kernel
environment. The shared traversal also checks private helpers used by those declarations. -/
open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc name _ =>
    if Name.isPrefixOf `Eigencompatibility (privateToUserName name) &&
        (declRangeExt.find? env name).isSome then acc.push name else acc
  if names.isEmpty then throwError "No Eigencompatibility declarations found"
  let (_, state) := ((names.forM CollectAxioms.collect).run env).run {}
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let extra := state.axioms.filter (!allowed.contains ·)
  unless extra.isEmpty do throwError "Unexpected axiom dependencies {extra}"
  logInfo m!"Checked {names.size} declarations. Axiom dependencies {state.axioms}"
