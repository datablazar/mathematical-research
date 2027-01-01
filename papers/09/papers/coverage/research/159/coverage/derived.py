"""Exact, dimensionless version of the motivating catalogue example.

This file works from the 466 selected tables without the catalogue. With
--source it verifies the original receipt, selection and every reduced endpoint.
--write is a separate, explicit operation to regenerate the reduced data.
"""

import argparse
import csv
import gzip
import io
import json
import sys
from collections import Counter, defaultdict
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "papers/review/round10/coverage"))
from screen import Link, fits

HERE = Path(__file__).resolve().parent
DATA = HERE / "groups.json.gz"


def derive():
    source = ROOT / "research/013/data"
    receipt = json.loads((source / "extended.json").read_text())
    raw = gzip.decompress((source / "extended.csv.gz").read_bytes())
    assert sha256(raw).hexdigest() == receipt["sha256"]
    records = list(csv.DictReader(io.StringIO(raw.decode())))
    assert len(records) == receipt["rows"] == 20802
    seen = defaultdict(list)
    measures = [("pl_orbsmax", 6), ("pl_orbper", 4), ("pl_insol", -3)]
    for record in records:
        if (record["tran_flag"], record["cb_flag"]) != ("1", "0"):
            continue
        row = {}
        for j, (measure, power) in enumerate(measures):
            entries = [record[measure + k] for k in ("", "err1", "err2")]
            if record[measure + "lim"] == "0" and all(entries):
                x, plus, minus = map(F, entries)
                if 0 < x + minus < x < x + plus:
                    row[j] = sorted(((x + minus) ** power, (x + plus) ** power))
        if len(row) >= 2:
            group = (record["hostname"], Link(record["pl_refname"]).urls[0])
            seen[group].append((record["pl_name"], row))
    tables = []
    for records in seen.values():
        if len(records) < 2 or len({name for name, row in records}) != len(records):
            continue
        table, scale = [], {}
        for _, row in records:
            # Column rescaling is a translation of the free column
            # parameter in the log model. All fits and subfits are preserved.
            for j, (lo, _) in row.items():
                scale.setdefault(j, lo)
            table.append(
                {str(j): [str(v / scale[j]) for v in ends] for j, ends in row.items()}
            )
        tables.append(table)
    return (json.dumps(tables, separators=(",", ":"), sort_keys=True) + "\n").encode()


def check(raw):
    counts = Counter()
    for group in json.loads(raw):
        rows = [
            {int(k): tuple(map(F, ends)) for k, ends in row.items()} for row in group
        ]
        assert len(rows) >= 2 and all(2 <= len(row) <= 3 for row in rows)
        assert all(
            j in range(3) and 0 < lo < hi for row in rows for j, (lo, hi) in row.items()
        )
        effective = sum(len(row) == 3 for row in rows) + len(
            {frozenset(r) for r in rows if len(r) == 2}
        )
        counts["tables"] += 1
        counts["rows"] += len(rows)
        local = all(fits(rows, j) for j in range(3))
        assert fits(rows) == local  # an empirical outcome specific to these tables
        if local:
            counts["local"] += 1
            counts["r>=3"] += int(effective >= 3)
            counts["max r"] = max(effective, counts["max r"])
    assert counts == {"tables": 466, "rows": 1214, "local": 457, "r>=3": 66, "max r": 7}
    print("Normalized tables", dict(sorted(counts.items())))
    # Exact obstruction as a negative control on the empirical implication.
    control = [
        {0: (F(1), F(1)), 1: (F(1), F(1))},
        {1: (F(1), F(1)), 2: (F(1), F(1))},
        {2: (F(1), F(1)), 0: (F(2), F(2))},
    ]
    assert all(fits(control, j) for j in range(3)) and not fits(control)
    print(
        "Local but infeasible control detected. Uncompressed SHA-256",
        sha256(raw).hexdigest(),
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    how = parser.add_mutually_exclusive_group()
    how.add_argument("--write", action="store_true")
    how.add_argument("--source", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Use an interpreter with assertions enabled")
    if args.write:
        raw = derive()
        check(raw)
        with gzip.GzipFile(filename=str(DATA), mode="wb", mtime=0) as f:
            f.write(raw)
    else:
        raw = gzip.decompress(DATA.read_bytes())
        if args.source:
            assert derive() == raw
            print("Source receipt and all reduced endpoints verified.")
        check(raw)
