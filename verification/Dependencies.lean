module
import Lean

/-! # Inspect the complete import graph, including private proofs

Run after building Solution. This check reads the full local module data
and walks types and proof terms. It supplements Lean's exported axiom data.
-/

open Lean

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Solution}] {} (level := .private)
  let mods := env.allImportedModuleNames
  let roots : Array Name := #[`HighDimPolya, `StrictPolya, `Solution]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let project := mods.map fun m => roots.any (·.isPrefixOf m)
  let decls := env.constants.fold (init := #[]) fun acc n _ =>
    match env.getModuleIdxFor? n with
    | some i => if project[i.toNat]! then acc.push n else acc
    | none => acc
  if decls.isEmpty || mods.contains `Challenge then
    throw <| IO.userError "Check the import graph of Solution"
  let mut pending := decls
  let mut seen : Std.HashSet Name := {}
  let mut used : NameSet := {}
  while let some name := pending.back? do
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some c := env.find? name
      | throw <| IO.userError s!"Missing dependency {name}"
    if let .axiomInfo _ := c then
      unless allowed.contains name do
        throw <| IO.userError s!"Unapproved axiom {name}"
      used := used.insert name
    for dep in c.getUsedConstantsAsSet do
      unless seen.contains dep do pending := pending.push dep
  IO.println s!"Checked {decls.size} project declarations including private declarations"
  IO.println s!"Visited {seen.size} declarations in total. Axioms used: {used.toList}"
