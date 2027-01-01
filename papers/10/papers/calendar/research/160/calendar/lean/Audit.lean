import Controls
import Lean

/-! Inspect every new declaration, including private and generated helpers. -/
open Lean
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let expected := #[`Spectrum, `Endpoints, `TailOrder, `FactorList, `GaussianPair,
    `PairLaw, `Principal, `CauchyAux, `Inverse, `PrincipalBases,
    `Frames, `PolarLaw, `RadialWeight, `ProjectionInverse, `Congruent,
    `SphereRotation, `Joint, `Controls]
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

open CalendarLaw
#print axioms recover_from_mixture
#print axioms transform
#print axioms identify
#print axioms recover_cosines
#print axioms projection_inverse
#print axioms Tests.overlap
#print axioms Tests.wrong_sign
#check CalendarLaw.projection_inverse
