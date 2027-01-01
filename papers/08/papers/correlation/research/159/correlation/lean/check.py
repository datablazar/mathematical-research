"""Compile and replay the standalone Pearson proofs using the pinned formal project."""
from pathlib import Path
import os
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
FORMAL = ROOT / "formal"
MODULES = {
    "FaceDegree": (
        "PearsonFace.individual_rectangles",
        "PearsonFace.endpoint",
        "PearsonFace.Local.certificate",
        "PearsonFace.Stationary.degree",
        "PearsonFace.Dominates.size",
        "PearsonFace.pearson_eq",
    ),
    "CommonDegree": (
        "PearsonFace.common_rectangle",
        "PearsonFace.Common.endpoint",
        "PearsonFace.Common.rank",
        "PearsonFace.positive_face",
    ),
    "DegreeFour": (
        "PearsonFive.maximum",
        "PearsonFive.maximizing_iff",
        "PearsonFive.boundary_cap",
        "PearsonFive.degree_four",
    ),
    "DegreeSix": (
        "PearsonSeven.edge_maximum",
        "PearsonSeven.squares_maximum",
        "PearsonSeven.degree_six",
        "PearsonSeven.degree_six_squares",
    ),
}

# Adapted from formal/Audit.lean. Inspect all declarations, including private helpers.
AUDIT = """
import Lean
open Lean

-- Both independent sources use the same Pearson objective.
example (x y : Fin 7 → ℝ) : PearsonFace.pearson x y = PearsonSeven.pearson x y := by
  rw [PearsonFace.pearson_eq]
  simp [PearsonFace.centered, PearsonFace.mean, PearsonSeven.pearson,
    PearsonSeven.centered, PearsonSeven.mean]

run_cmd do
  let env ← getEnv
  let targets : Array Name := #[TARGETS]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if targets.contains mod then
      seen := seen + 1
      unless !data.constants.isEmpty do throwError "Empty module {mod}"
      for c in data.constants do
        if c.isUnsafe then throwError "Unsafe declaration {c.name}"
        for ax in (← collectAxioms c.name) do
          unless allowed.contains ax do throwError "Unexpected axiom {ax} in {c.name}"
      IO.println s!"{mod} checked {data.constants.size} declarations"
  unless seen == targets.size do throwError "Missing audited module"
"""


def run(*args: str, env: dict[str, str]) -> str:
    proc = subprocess.run(args, cwd=FORMAL, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(proc.stdout, end="", flush=True)
    proc.check_returncode()
    return proc.stdout


def main() -> None:
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "2"
    scratch = ROOT / "tmp" / "159" / "degreeproof"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch) as temp:
        out = Path(temp)
        env["LEAN_PATH"] = temp
        for module, names in MODULES.items():
            text = run("lake", "env", "lean", "-DwarningAsError=true", "-R", str(HERE),
                       "-o", str(out / f"{module}.olean"), str(HERE / f"{module}.lean"), env=env)
            printed = re.findall(r"^'([^']+)' depends on axioms:", text, re.M)
            if sorted(printed) != sorted(names):
                raise SystemExit(f"Unexpected axiom report for {module} {printed}")
        audit = out / "Inspect.lean"
        imports = "".join(f"import {mod}\n" for mod in MODULES)
        targets = ", ".join(f"`{mod}" for mod in MODULES)
        audit.write_text(imports + AUDIT.replace("TARGETS", targets), encoding="utf-8")
        text = run("lake", "env", "leanchecker", "--verbose", *MODULES, env=env)
        if sorted(re.findall(r"^replaying (\S+)\s*$", text, re.M)) != sorted(MODULES):
            raise SystemExit("Incomplete replay")
        run("lake", "env", "lean", "-DwarningAsError=true", str(audit), env=env)
    print("Pearson proofs passed compilation, module replay and axiom checks.")


if __name__ == "__main__":
    main()
