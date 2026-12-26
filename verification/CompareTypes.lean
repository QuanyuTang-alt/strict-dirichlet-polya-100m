module
import Lean

/-! # Compare the elaborated statements before exporting proofs

The Challenge and Solution live in separate environments. Even matching text
can elaborate to different constants if instance search sees extra imports.
Read the compiled modules as data so neither proof entry point imports the other.
-/

open Lean

private def declarations (m : Name) : IO (Array ConstantInfo) := do
  let (mod, _) ← readModuleData (← findOLean m)
  return mod.constants

private def lookupDecl (decls : Array ConstantInfo) (name : Name) : IO ConstantInfo := do
  let some info := decls.find? (fun c => c.name == name)
    | throw <| IO.userError s!"Missing exported declaration {name}"
  return info

private def compareTypes (challenge other : Array ConstantInfo) (name : Name)
    (compareValue : Bool) : IO Unit := do
  let a ← lookupDecl challenge name
  let b ← lookupDecl other name
  unless a.levelParams == b.levelParams && a.type == b.type do
    throw <| IO.userError s!"Different elaborated types for {name}"
  if compareValue then
    unless a.value?.isSome && a.value? == b.value? do
      throw <| IO.userError s!"Different or missing definition bodies for {name}"

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let challenge ← declarations `Challenge
  let statement ← declarations `StrictPolya.Statement
  let solution ← declarations `Solution
  let definitions := #[`StrictPolya.Space, `StrictPolya.Jet, `StrictPolya.formDomain,
    `StrictPolya.trialLevels, `StrictPolya.eigenvalue, `StrictPolya.count, `StrictPolya.vol,
    `StrictPolya.omega, `StrictPolya.gaussian, `StrictPolya.heatContent]
  let targets := #[`StrictPolya.counting_bound, `StrictPolya.strict_polya,
    `StrictPolya.spectral_data, `StrictPolya.operator_spectrum]
  for n in definitions do compareTypes challenge statement n true
  for n in targets do compareTypes challenge solution n false
  IO.println s!"Matched {definitions.size} compiled definitions and {targets.size} theorem types"
