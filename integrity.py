"""Verify the release manifest."""
from pathlib import Path
import hashlib, sys, json, re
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
aliases = {}
for item in json.loads((root / 'papers.json').read_text()):
    uid, number = item['manuscript_id'], item['number']
    if not re.fullmatch(r'(NM|BS)-[0-9]{3,}', uid) or (number != uid and not re.fullmatch(r'[0-9]{2}', number)):
        raise SystemExit("Invalid identifier")
    if uid in aliases or number in aliases or item['catalogue'] not in expected:
        raise SystemExit("Duplicate identifier or missing index")
    if item['guide'] != f'papers/{number}/EVIDENCE.md' or uid not in (root/item['catalogue']).read_text():
        raise SystemExit("Inconsistent catalogue entry")
    aliases[uid] = aliases[number] = number
if len(sys.argv) == 1:
    print(f"Verified {len(expected)} files")
elif len(sys.argv) == 2 and sys.argv[1] in aliases:
    print(aliases[sys.argv[1]])
else:
    raise SystemExit("Unknown manuscript ID or alias")
