import Lean
import Lean.Replay

/-!
Replay the proof module into a fresh environment containing only Std and
its imports. This is a second check by the same Lean kernel, not a separate
implementation of the kernel. The proof file does not import this driver.
-/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Std}] {} (trustLevel := 0)
  let env ← importModules #[{module := `DualityObstruction}] {} (trustLevel := 0)
  let some idx := env.header.moduleNames.findIdx? (· == `DualityObstruction)
    | throw (IO.userError "Missing compiled proof")
  let items := env.header.moduleData[idx]!.constants
  let mut tbl : Std.HashMap Name ConstantInfo := {}
  let mut safe := 0
  for ci in items do
    -- Lean's code generator emits unsafe helper declarations, e.g.
    -- _elambda wrappers. They are not proof terms. Omit them entirely.
    if ci.isUnsafe || ci.isPartial then continue
    if let .axiomInfo _ := ci then
      throw (IO.userError s!"Unexpected axiom: {ci.name}")
    safe := safe + 1
    tbl := tbl.insert ci.name ci
  let checked ← Environment.replay tbl base
  for ci in items do
    if !ci.isUnsafe && !ci.isPartial && !checked.contains ci.name then
      throw (IO.userError s!"Not replayed: {ci.name}")
  let mut state : CollectAxioms.State := {}
  for (name, _) in tbl.toList do
    let (_, s) := ((CollectAxioms.collect name).run checked).run state
    state := s
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throw (IO.userError s!"Unapproved dependency: {ax}")
  IO.println s!"Axioms of the replayed declarations: {state.axioms}"
  for n in [`EGH.Ambient.no_ambient_five, `EGH.Ambient.no_ambient_functor, `EGH.Spherical.no_untwisted_five,
            `EGH.Spherical.no_untwisted, `EGH.Spherical.no_supported_diagram,
            `EGH.Control.fails_duality] do
    unless (checked.find? n).any (fun ci => ci matches .thmInfo _) do
      throw (IO.userError s!"No theorem named {n}")
    IO.println s!"Kernel replay OK: {n}"
  IO.println s!"Replayed {safe} safe, non-partial declarations. No new logical axioms."
