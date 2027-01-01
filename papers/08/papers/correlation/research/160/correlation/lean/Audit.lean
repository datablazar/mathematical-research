import SupportTests
import Lean

/-! Inspect every new declaration, including private and generated helpers. -/
open Lean
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let expected := #[`ThreeCorners, `SupportBase, `SupportCorners, `SupportMean,
    `SupportPositive, `SupportUnit, `Locations, `SupportTests]
  let mut seen := #[]
  let mut total : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if expected.contains name then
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

#print axioms PearsonCorners.maximum
#print axioms PearsonCorners.maximizing_iff
#print axioms PearsonSupport.negative_corners
#print axioms PearsonSupport.nonpositive_support
#print axioms PearsonSupport.positive_support
#print axioms PearsonSupport.unit_support
#print axioms PearsonSupport.recorded_mean
#print axioms PearsonSupport.mean_endpoint
#print axioms PearsonSupport.minimum_five
#print axioms PearsonCorners.three_required
#print axioms PearsonCorners.mean_essential
#print axioms PearsonSupport.Tests.no_single_corner_fit
#check PearsonSupport.mean_endpoint
#check PearsonCorners.maximum
#check PearsonCorners.maximizing_iff
