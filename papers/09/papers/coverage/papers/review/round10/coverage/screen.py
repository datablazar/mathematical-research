"""Independent exact replay of the frozen three-column catalogue screen.

Run from the project root. No network. Parse the source URL as HTML.
Check feasibility in the original bipartite graph using multiplicative
potentials. No column elimination, logarithms or floating-point operations.
"""
import csv
import gzip
import hashlib
import io
import json
from collections import defaultdict, Counter
from fractions import Fraction as F
from html.parser import HTMLParser
from pathlib import Path


class Link(HTMLParser):
    def __init__(self, text):
        super().__init__()
        self.urls = []
        self.feed(text)
        self.close()
        assert len(self.urls) == 1

    def handle_starttag(self, tag, attrs):
        if tag == 'a':
            self.urls.append(dict(attrs)['href'])


def fits(rows, omitted=-1):
    # lo <= X_row/Y_col <= hi. Each edge gives an upper bound on
    # one endpoint as a positive multiple of the other.
    n = len(rows) + 3
    value = [F(1)] * n
    edges = []
    for j, row in enumerate(rows, start=3):
        for i, (lo, hi) in row.items():
            if i != omitted:
                edges.extend([(i, j, hi), (j, i, 1 / lo)])
    for _ in range(n):
        moved = False
        for i, j, factor in edges:
            bound = value[i] * factor
            if value[j] > bound:
                value[j] = bound
                moved = True
        if not moved:
            assert all(lo <= value[j] / value[i] <= hi
                       for j, row in enumerate(rows, start=3)
                       for i, (lo, hi) in row.items() if i != omitted)
            return True
    # A strict improvement after n-1 passes requires a product < 1 cycle.
    return False


def run():
    root = Path('research/013/data')
    raw = gzip.decompress((root / 'extended.csv.gz').read_bytes())
    receipt = json.loads((root / 'extended.json').read_text())
    assert receipt['sha256'] == hashlib.sha256(raw).hexdigest()
    data = list(csv.DictReader(io.StringIO(raw.decode())))
    assert len(data) == receipt['rows']
    print('snapshot', receipt['utc'], 'rows', len(data), 'uncompressed SHA-256',
          receipt['sha256'])
    groups = defaultdict(list)
    for record in data:
        if record['tran_flag'] != '1' or record['cb_flag'] != '0':
            continue
        row = {}
        for j, (key, exponent) in enumerate([('pl_orbsmax', 6), ('pl_orbper', 4),
                                             ('pl_insol', -3)]):
            values = [record[key + ext] for ext in ('err2', '', 'err1')]
            if record[key + 'lim'] != '0' or not all(values):
                continue
            left, mid, right = map(F, values)
            if not (0 < mid + left < mid < mid + right):
                continue
            row[j] = sorted(((mid + left)**exponent, (mid + right)**exponent))
        if len(row) >= 2:
            groups[record['hostname'], Link(record['pl_refname']).urls[0]].append(
                (record['pl_name'], row))
    result = Counter()
    for records in groups.values():
        if len(records) < 2 or len({n for n, _ in records}) != len(records):
            continue
        rows = [row for _, row in records]
        effective = sum(len(row) == 3 for row in rows)
        effective += len({frozenset(row) for row in rows if len(row) == 2})
        result['tables'] += 1
        result['records'] += len(rows)
        if all(fits(rows, k) for k in range(3)):
            result['all pairs'] += 1
            result['r>=3'] += int(effective >= 3)
            result['max compatible r'] = max(result['max compatible r'], effective)
            assert fits(rows)
        else:
            result['failed pair'] += 1
            assert not fits(rows)
    assert result == {'tables': 466, 'records': 1214, 'failed pair': 9,
                      'all pairs': 457, 'r>=3': 66, 'max compatible r': 7}
    print('counts', dict(sorted(result.items())))
    # All pairs feasible does not imply joint feasibility. Here the product
    # round the three-column cycle is nonunit even though all pairs pass.
    rows = [{0: (F(1), F(1)), 1: (F(1), F(1))},
            {1: (F(1), F(1)), 2: (F(1), F(1))},
            {0: (F(2), F(2)), 2: (F(1), F(1))}]
    assert all(fits(rows, k) for k in range(3)) and not fits(rows)
    print('control: product discrepancy passes every deletion and fails jointly')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O. Checks use assertions.')
    run()
