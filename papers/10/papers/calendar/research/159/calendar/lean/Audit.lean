import NineVisits
import Lean

/-! Check every imported declaration in the supplementary modules,
including private declarations and auxiliary definitions. -/
open Lean

run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`NineVisits).isPrefixOf mod then
      if data.constants.isEmpty then throwError "Empty module {mod}"
      modules := modules + 1
      for c in data.constants do
        if c.isUnsafe then throwError "Unsafe declaration {c.name}"
        for ax in (← collectAxioms c.name) do
          unless allowed.contains ax do
            throwError "Unexpected axiom {ax} in {c.name}"
        declarations := declarations + 1
      IO.println s!"audited {mod}"
  unless modules == 9 do throwError "Expected nine modules, saw {modules}"
  IO.println s!"Checked {declarations} declarations in {modules} supplementary modules."

#print axioms NineVisits.shift_control
#print axioms NineVisits.same_window
#print axioms NineVisits.ranks
#print axioms NineVisits.impossible_C
#print axioms NineVisits.possible_D
#print axioms NineVisits.positive_joint_D
#print axioms NineVisits.zero_variance_control
#print axioms NineVisits.denominator_positive
#print axioms NineVisits.strict_iid
#print axioms NineVisits.leastSquares_eq
#print axioms NineVisits.alarm_measurable
#print axioms NineVisits.strict_leastSquares
#print axioms NineVisits.calendar_counterexample
