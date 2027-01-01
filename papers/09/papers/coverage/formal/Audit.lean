import BlueSkies
import Lean

/-! Inspect the declarations in imported project modules. Enumerating the module
data also catches auxiliary lemmas and declarations outside our namespace. -/
open Lean

run_cmd do
  let env ← getEnv
  let approved := #[`propext, `Quot.sound, `Classical.choice]
  let mut modules := 0
  let mut checked := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`BlueSkies).isPrefixOf mod && mod != `BlueSkies then
      modules := modules + 1
      let mut declarations := 0
      let mut lemmas := 0
      for c in data.constants do
        let name := c.name
        if c.isUnsafe then
          throwError "Unexpected unsafe declaration: {name}"
        for ax in (← collectAxioms name) do
          unless approved.contains ax do
            throwError "Unapproved axiom {ax} in {name}"
        if c.isTheorem && !name.isInternal && !isPrivateName name then
          IO.println s!"#proof {mod} {name}"
          lemmas := lemmas + 1
        declarations := declarations + 1
      unless declarations > 0 do throwError "Empty module {mod}"
      checked := checked + declarations
      IO.println s!"{mod} \t{lemmas} named public theorems, {declarations} declarations"
  unless modules > 0 do throwError "No modules in audit"
  IO.println s!"Checked {checked} declarations in {modules} modules. Axioms within allowlist."
