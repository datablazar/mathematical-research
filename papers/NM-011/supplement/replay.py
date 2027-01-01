"""Offline supplement replay. Inspect all sources before executing them."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
MATHLIB = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
LEAN = "4.37.1"
COMMIT = "6be762c4573d467cf3159beda61a8e74cc269a36"


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def checksums(root):
    lines = []
    for path in sorted(root.rglob("*")):
        require(not path.is_symlink(), f"Unexpected symlink {path}")
        if path.is_file() and path != root / "SHA256SUMS":
            lines.append(
                hashlib.sha256(path.read_bytes()).hexdigest()
                + "  "
                + path.relative_to(root).as_posix()
                + "\n"
            )
    return "".join(lines)


def run(cmd, cwd, env=None, timeout=240):
    proc = subprocess.run(
        cmd,
        cwd=cwd,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        env=env,
        timeout=timeout,
    )
    require(proc.returncode == 0, f"{cmd[0]} failed\n" + proc.stdout[-2800:])
    return proc.stdout


def pinned(root, sha):
    require(
        run(["git", "rev-parse", "HEAD"], root).strip() == sha,
        f"Version drift for {root.name}",
    )
    run(["git", "--no-optional-locks", "diff", "--quiet", "HEAD", "--"], root)


def formal(root, spec, tmp):
    require(os.environ.get("MATHLIB"), "Set MATHLIB to the prebuilt mathlib checkout")
    lib = Path(os.environ["MATHLIB"]).resolve()
    pinned(lib, MATHLIB)
    manifest = (root / "mathlib-manifest.json").read_bytes()
    require(
        (lib / "lake-manifest.json").read_bytes() == manifest,
        "Dependency manifest drift",
    )
    paths = [tmp, lib / ".lake/build/lib/lean"]
    for dep in json.loads(manifest)["packages"]:
        d = lib / ".lake/packages" / dep["name"]
        pinned(d, dep["rev"])
        if (d / ".lake/build/lib/lean").is_dir():
            paths.append(d / ".lake/build/lib/lean")
    env = dict(
        os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)), LEAN_NUM_THREADS="1"
    )
    if env.get("LEAN_BIN"):
        env["PATH"] = str(Path(env["LEAN_BIN"]).resolve()) + os.pathsep + env["PATH"]
    env.pop("LEAN_SYSROOT", None)
    shutil.copyfile(root / "lean-toolchain", tmp / "lean-toolchain")
    version = run(["lean", "--version"], tmp, env)
    require(
        f"version {LEAN}," in version and COMMIT in version, "Unexpected Lean toolchain"
    )
    compiler = ["lean", "-j1", "-DwarningAsError=true"]
    imports = []
    for name in spec["modules"]:
        src = name + ".lean"
        shutil.copyfile(root / src, tmp / src)
        run(compiler + ["-o", name + ".olean", src], tmp, env)
        raw = run(["leanchecker", "-v", name], tmp, env)
        require("replaying " + name in raw, "Missing kernel replay for " + name)
        imports.append("import " + name)
    # Inspect the types and dependencies of the compiled declarations by name.
    inspect = imports + ["#print " + d for d in spec["definitions"]]
    for name in spec["statements"]:
        inspect.extend(["#check " + name, "#print axioms " + name])
    (tmp / "Inspect.lean").write_text("\n".join(inspect) + "\n")
    audit = run(compiler + ["Inspect.lean"], tmp, env)
    records = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$", audit, re.M)
    require(
        [name for name, _ in records] == spec["statements"],
        "Missing or unexpected declarations",
    )
    for name, axioms in records:
        require(
            set(axioms.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"},
            "Unapproved axiom in " + name,
        )
    return audit


def trial(root, kind):
    spec = json.loads((root / "spec.json").read_text())
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        if kind == "lean":
            return formal(root, spec, tmp)
        if kind == "python":
            parts = []
            for study in ["check.py"] + spec.get("python_extra", []):
                require(Path(study).name == study and study.endswith(".py"), "Python input")
                shutil.copyfile(root / study, tmp / study)
                parts.append(run([sys.executable, "-I", "-B", study], tmp))
            return "".join(parts)
        require(kind == "wolfram", "Unknown check")
        parts = []
        for study in spec["wolfram"]:
            shutil.copyfile(root / study, tmp / study)
            result = run(["wolframscript", "-file", study], tmp)
            require(
                result.strip() and "FAILED" not in result and "::" not in result,
                "Unexpected Wolfram output from " + study + "\n" + result[:1500],
            )
            parts.append(study + "\n" + result)
        return "".join(parts)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--only", choices=("integrity", "python", "wolfram", "lean"))
    opt = cli.parse_args()
    require(
        checksums(HERE) == (HERE / "SHA256SUMS").read_text(),
        "Modified, missing or extra files",
    )
    print("PASS file integrity", flush=True)
    for kind in ("python", "wolfram", "lean"):
        if opt.only in (None, kind):
            result = trial(HERE, kind)
            expected = (HERE / "expected" / (kind + ".txt")).read_text()
            require(
                result == expected, "Unexpected " + kind + " output\n" + result[:1800]
            )
            print("PASS " + kind + " replay", flush=True)


if __name__ == "__main__":
    main()
