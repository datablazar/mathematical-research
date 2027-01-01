"""Exact primal and dual tests of the many-column interval examples.

All input endpoints, column assignments and objective weights are integers.
The calculation on column potentials optimises the dual on the original
cells without projecting a failed assignment or using the simplex lemma.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product


def instance(d, width, m):
    # D units of length represent 1 in the normalised table.
    base = (d-1)**2 + 1
    D = d*(d-1)*base**m
    heights = [D // base**(m-j) for j in range(m)]
    k = d if d == width else width-1
    Z = sum((k-1)**j for j in range(m))
    H = (k-2)*Z + 1
    rows = []
    for i in range(d):
        rows.append(({i: (D//d, 2*D), (i+1) % d: (-D, 0)}, H))
    for j, h in enumerate(heights):
        assert h % (d-1) == 0 and h*d < D
        for start in range(d):
            s = [D-h//(d-1)] * d
            s[start] = h
            col = {(start+i) % d for i in range(width)}
            ell = 0
            band = {}
            for i in range(d):
                if i in col:
                    l = ell-i*(D//d)
                    band[i] = (l, l+s[i]+s[i-1]-D)
                ell += D-s[(i+1) % d]
            assert ell == D and all(l < u for l, u in band.values())
            rows.append((band, (k-1)**(m-1-j)))
    loss = F(k*Z+H, d*(width*Z+2*H))
    return D, heights, rows, loss


def supports(d, width, D, heights, *, cyclic):
    k = d if d == width else width-1
    pows = [(k-1)**j for j in range(len(heights))]
    Z = sum(pows)
    edge = F((2*k-width)*Z, (2*k+width-4)*Z + 2)
    for i in range(d):
        yield assign(d, D, {i: D}), (1-edge)/d
    for h, w in zip(heights, pows, strict=True):
        pairs = ([(i,(i+1)%d) for i in range(d)] if cyclic else
                 list(permutations(range(d), 2)))
        for i,j in pairs:
            yield assign(d, D, {i: h, j: D-h}), edge*w/(Z*len(pairs))


def assign(d, D, shift):
    y = [0]
    for i in range(d):
        y.append(y[-1] + D//d - shift.get(i, 0))
    assert y[-1] == 0
    return y[:-1]


def compatible(row, y, omit=None):
    spans = [(l+y[i],u+y[i]) for i,(l,u) in row.items() if i != omit]
    return not spans or max(l for l,u in spans) <= min(u for l,u in spans)


def primal(d, rows, loss, samples):
    """Allocate deletion probabilities directly from shifted interval intersections."""
    assert sum(p for y,p in samples) == 1
    for i in range(d):
        assert all(compatible(row, samples[i][0], i) for row, _ in rows)
    for row, _ in rows:
        needs = Counter()
        for y, p in samples:
            if not compatible(row, y):
                allowed = frozenset(i for i in row if compatible(row, y, i))
                assert allowed
                needs[allowed] += p
        # Fractional Hall tests, including the empty set.
        for k in range(len(row)+1):
            for subset in combinations(row, k):
                assert sum(p for A,p in needs.items() if A.issubset(subset)) <= k*loss


def column_vertices(d, rows):
    """Vertices of the arrangement y[j]-y[i] = endpoint difference.

    Fix y[0]=0. Pick every labelled spanning tree by a Prüfer word. On each
    tree edge equate a translated left endpoint to a right endpoint in the
    same row. Tight rows need no prior classification. Each closed region
    of this connected arrangement is pointed, so has a vertex, and passing
    to a boundary cannot destroy intersection of closed intervals.
    """
    ties = defaultdict(set)
    for row,_ in rows:
        for i,j in permutations(row,2):
            ties[i,j].add(row[i][0]-row[j][1])
            ties[i,j].add(row[i][1]-row[j][0])
    for code in product(range(d), repeat=d-2):
        left = set(range(d))
        tree = defaultdict(list)
        for index, to in enumerate(code):
            leaf = min(left.difference(code[index:]))
            tree[leaf].append(to)
            tree[to].append(leaf)
            left.remove(leaf)
        a,b = sorted(left)
        tree[a].append(b)
        tree[b].append(a)
        visit = [0]
        edges = []
        for i in visit:
            for j in tree[i]:
                if j not in visit:
                    visit.append(j)
                    edges.append((i,j))
        assert len(edges) == d-1
        for values in product(*(ties[e] for e in edges)):
            y = [0]*d
            for (i,j), diff in zip(edges,values,strict=True):
                y[j] = y[i]+diff
            yield tuple(y)


def missing(row, y):
    # Ignoring heights, conflicts and orientations, maximise depth over x.
    return len(row) - max(sum(a+y[j] <= l+y[i] <= b+y[j] for j,(a,b) in row.items())
                          for i,(l,_) in row.items())


def original_dual(d, rows, loss):
    target = loss * sum(len(row)*weight for row,weight in rows)
    assert target.denominator == 1
    nodes = set(column_vertices(d,rows))
    tight = False
    for y in nodes:
        cost = 0
        for row, weight in rows:
            cost += weight*missing(row, y)
            if cost > target:
                break
        assert cost >= target, (cost,target,y)
        tight |= cost == target
    assert tight
    return len(nodes)


def boxes(d, D, rows, loss):
    """Second dual check on larger instances using a relaxed problem.

    Use only the oriented adjacent pair lower bounds read from the original
    intervals. A row with any violated pair has at least one missed cell.
    Round each deficit up to the next slack (with 0 and D included). Keep
    every resulting box whose upper corner has sum at least D.
    """
    k = defaultdict(list)
    for j,(row,w) in enumerate(rows):
        for i,(l,_) in row.items():
            if (i+1)%d in row:
                s = D//d - l + row[(i+1)%d][1]
                assert 0 <= s <= D
                k[i].append((s,j))
    choices = []
    for i in range(d):
        levels = {0,D}.union(s for s,j in k[i])
        choices.append([(x,sum(1 << j for s,j in k[i] if s < x)) for x in levels])
    target = loss * sum(len(row)*weight for row,weight in rows)
    assert target.denominator == 1
    all_rows = tuple(w for _,w in rows)
    best = sum(all_rows)
    checks = 0

    def visit(i, total, bits, penalty):
        nonlocal best, checks
        if penalty >= best:
            return
        if i == d:
            if total >= D:
                best = penalty
            return
        for x, mask in choices[i]:
            checks += 1
            extra = mask & ~bits
            price = penalty
            while extra and price < best:
                bit = extra & -extra
                price += all_rows[bit.bit_length()-1]
                extra ^= bit
            visit(i+1, total+x, bits|mask, price)
    visit(0, 0, 0, 0)
    assert best == target, (d,best,target)
    return checks


def allocation_figure():
    """Reconstruct the left-hand triangle in the translated cell coordinates."""
    row = {0: (0, 3), 1: (-5, -2), 2: (-10, 8)}
    flows = ((4, 3, 0), (0, 2, 2), (1, 0, 3))
    masses = [F(0)]*3
    clean = 0
    for y, prob in supports(3, 3, 24, [6], cyclic=True):
        failures = [(i, j) for i, j in permutations(range(3), 2)
                    if row[i][0]+y[i] > row[j][1]+y[j]]
        if not failures:
            clean += 21*prob
            continue
        (i, j), = failures
        assert j == (i+1) % 3
        masses[i] += 21*prob
        for k, amount in enumerate(flows[i]):
            if amount:
                assert compatible(row, y, k)
    assert masses == [sum(f) for f in flows] == [7, 4, 4]
    assert clean == 6 and list(map(sum, zip(*flows))) == [5, 5, 5]


def check():
    allocation_figure()
    vertices = 0
    dual_tests = 0
    direct = 0
    tested = 0
    for d in range(3,8):
        for w in range(2,d+1):
            for m in ([0] if w == 2 else [1,2,3,5]):
                D, heights, rows, loss = instance(d, w, m)
                for cyclic in (True, False):
                    samples = list(supports(d, w, D, heights, cyclic=cyclic))
                    primal(d, rows, loss, samples)
                dual_tests += boxes(d, D, rows, loss)
                tested += 1
                if d == 3 or d == 4 and m <= 3 or d == 5 and m <= 1 and w <= 3:
                    vertices += original_dual(d, rows, loss)
                    direct += 1
                    print(f'd={d}, width={w}, scales={m}: {1-loss}', flush=True)
    print(f'{tested} tables with two primal laws, {dual_tests} adjacent-bound branches.')
    print(f'{direct} full column-arrangement checks over {vertices} distinct vertices.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check()
