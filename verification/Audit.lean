module
import Solution
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! # Axiom check for the exported project declarations -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let roots : Array Name := #[`HighDimPolya, `StrictPolya, `Solution]
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let names : Array Name := env.constants.fold (init := #[]) fun acc n _ =>
    match env.getModuleIdxFor? n with
    | some idx =>
      match modules[idx.toNat]? with
      | some m => if roots.any (·.isPrefixOf m) then acc.push n else acc
      | none => acc
    | none => acc
  if modules.contains `Challenge then throwError "Solution must be independent of Challenge"
  for target in #[``StrictPolya.counting_bound, ``StrictPolya.strict_polya,
      ``StrictPolya.spectral_data, ``StrictPolya.operator_spectrum,
      ``StrictPolya.counting_bound_pairing] do
    unless names.contains target do throwError "Missing audited result: {target}"
  for n in names do
    let axioms ← collectAxioms n
    let rejected := axioms.filter (fun a => !allowed.contains a)
    unless rejected.isEmpty do
      throwError "{n} depends on disallowed axioms: {rejected.toList}"
  logInfo m!"Axiom audit passed for {names.size} exported project declarations"

#print axioms DirichletPolya.FreeHeat.generator
#print axioms StrictPolya.heatContent_eq_pairing
#print axioms StrictPolya.count_empty
#print axioms StrictPolya.Rows.short_bound
#print axioms StrictPolya.counting_bound
#print axioms StrictPolya.strict_polya
#print axioms StrictPolya.spectral_data
#print axioms StrictPolya.operator_spectrum
#print axioms StrictPolya.counting_bound_pairing
