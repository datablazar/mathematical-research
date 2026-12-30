"""Verify the release manifest."""
from pathlib import Path
import hashlib
root = Path(__file__).resolve().parent
expected = set()
for line in (root / "SHA256SUMS").read_text().splitlines():
    digest, name = line.split("  ", 1)
    path = root / name
    if (name in expected or not path.is_file() or path.is_symlink()
            or root not in path.resolve().parents
            or hashlib.sha256(path.read_bytes()).hexdigest() != digest):
        raise SystemExit(f"Missing or changed file {name}")
    expected.add(name)
for path in (root / "papers").rglob("*"):
    if path.is_file() and path.relative_to(root).as_posix() not in expected:
        raise SystemExit(f"Unexpected evidence file {path}")
print(f"Verified {len(expected)} files")
