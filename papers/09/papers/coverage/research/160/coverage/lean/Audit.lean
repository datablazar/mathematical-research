import ExtraResult
import Lean

/-! Inspect every new declaration, including private and generated helpers. -/
open Lean
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let expected := #[`ExtraBase, `ExtraFork, `ExtraInterior, `ExtraMass, `ExtraNear,
                    `ExtraPath, `ExtraPrice, `ExtraResult, `ExtraReverse, `ExtraShape]
  let mut seen := #[]
  let mut total : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if name.toString.startsWith "Extra" then
      unless expected.contains name do throwError "Unexpected extra module {name}"
      if data.constants.isEmpty then throwError "Empty module {name}"
      seen := seen.push name
      for c in data.constants do
        if c.isUnsafe then throwError "Unsafe declaration {c.name}"
        for ax in (← collectAxioms c.name) do
          unless allowed.contains ax do
            throwError "Unexpected axiom {ax} in {c.name}"
        total := total+1
      IO.println s!"audited {name}"
  unless expected.all (seen.contains ·) do throwError "Missing module in {seen}"
  IO.println s!"Checked {total} declarations in {seen.size} supplemental modules."

open BlueSkies.CoverageScales.Triples.Extra
#print axioms guarantee
#print axioms sharp
#print axioms five
#print axioms correction
