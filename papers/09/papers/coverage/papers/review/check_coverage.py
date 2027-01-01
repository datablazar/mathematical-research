"""Independent check via minimal transversals of negative cycles. Python 3.11+, SciPy."""
from fractions import Fraction as F
from itertools import permutations, product
from random import Random
from scipy.optimize import linprog


def solve(rows):
    # Enumerate cycles directly on x,y variables. Each row gives two-edge
    # paths y_i -> x_r -> y_j. Pairwise consistency rules out four-cycles.
    index = {(r,i): k for k,(r,i) in
             enumerate((r,i) for r,row in enumerate(rows) for i in row)}
    arcs = {}
    for i,j in permutations(range(3), 2):
        arcs[i,j] = [(row[i][1]-row[j][0], (1<<index[r,i]) | (1<<index[r,j]))
                     for r,row in enumerate(rows) if i in row and j in row]
    forbidden = set()
    for order in [(0,1), (0,2), (1,2), (0,1,2), (0,2,1)]:
        for cycle in product(*(arcs[i,j] for i,j in zip(order,order[1:]+order[:1]))):
            if sum(cost for cost,_ in cycle)<0:
                mask = 0
                for _,bits in cycle:
                    mask |= bits
                assert mask.bit_count()==6
                forbidden.add(mask)
    # A miss set suffices exactly if it hits every negative cycle.
    cuts = {0}
    n = len(index)
    for mask in sorted(forbidden):
        keep = {x for x in cuts if x&mask}
        for x in cuts-keep:
            for i in range(n):
                if mask>>i&1:
                    z = x | (1<<i)
                    if all(c&z!=c for c in keep):
                        keep.add(z)
        cuts = keep
    # All new candidates extend distinct minimal non-hitting sets by a
    # single bit from this mask. They cannot dominate one another.
    cuts = sorted(cuts)
    incidence = [[(x>>i)&1 for x in cuts] for i in range(n)]
    sol = linprog([0]*len(cuts)+[1], A_ub=[a+[-1] for a in incidence], b_ub=[0]*n,
                  A_eq=[[1]*len(cuts)+[0]], b_eq=[1], method='highs-ds')
    assert sol.success
    rat = lambda x: F(float(x)).limit_denominator(1000000)
    p = list(map(rat,sol.x[:-1]))
    w = [rat(-v) for v in sol.ineqlin.marginals]
    t = rat(sol.fun)
    assert sum(p)==1 and min(p)>=0 and all(
        sum(p[j] for j,x in enumerate(cuts) if x>>i&1)<=t for i in range(n))
    if t:
        assert sum(w)==1 and min(w)>=0 and all(
            sum(w[i] for i in range(n) if x>>i&1)>=t for x in cuts)
    return 1-t,len(forbidden),len(cuts)


def witness(word, pairs, expand):
    unit = 24*8**len(word)
    rows = []
    for k in range(3+len(word)):
        color = k if k<3 else int(word[k-3])-1
        h = 0 if k<3 else 24*8**(k-3)
        s = [unit-h//2]*3
        s[color] = h
        row,lower = {},0
        for i in range(3):
            upper = lower+unit-s[(i+1)%3]
            row[i] = lower,upper+expand
            lower = upper-unit//3
        assert lower==0
        if k<pairs:
            del row[(k+2)%3]
        rows.append(row)
    return rows


if __name__ == '__main__':
    for word,expected in zip(('', '1', '12', '121', '3211', '13211', '213211'),
                             ('5/6','7/9','7/9','16/21','3/4','3/4','29/39')):
        for pairs,expand in product(range(4),range(2)):
            table = witness(word,pairs,expand)
            result = solve(table)
            assert result[0]==F(expected), (word,pairs,expand,result)
        print('r',3+len(word),'last sparse witness (coverage, cycles, cuts)',result)
    # Non-extremal inputs retain one anchor for each difference,
    # while incidental slacks are unrelated and frequently tied.
    rng = Random(34691)
    total = equal = 0
    for _ in range(240):
        m = rng.randrange(6)
        pairs = rng.randrange(1,4)
        rows = witness('',pairs,0)
        for __ in range(m):
            while True:
                row = {i:(rng.randrange(-25,6),rng.randrange(6,30)) for i in range(3)}
                if all(row[i][1]-row[(i+1)%3][0]>=8 for i in range(3)):
                    rows.append(row)
                    break
        rows.extend([rows[0].copy(), {rng.randrange(3):(0,0)}])
        if rng.randrange(2):
            rows = [{i:(-b,-a) for i,(a,b) in row.items()} for row in rows]
        q = solve(rows)[0]
        bound = [F(5,6),F(7,9),F(7,9),F(16,21),F(3,4),F(3,4)][m]
        assert q>=bound
        total += 1
        equal += q==bound
    print('perturbed tables',total,'equal to bound',equal)

    # Repeat the application by multiplying ratios of two-edge
    # projections around every simple directed cycle on column vertices.
    import csv, gzip
    from collections import defaultdict, Counter
    tables = defaultdict(list)
    with gzip.open('research/013/data/extended.csv.gz','rt') as source:
        for record in csv.DictReader(source):
            if (record['tran_flag'],record['cb_flag']) != ('1','0'):
                continue
            row = {}
            for j,(key,power) in enumerate([('pl_orbper',4),('pl_orbsmax',6),('pl_insol',-3)]):
                if record[key+'lim']!='0' or any(not record[key+t] for t in ('','err1','err2')):
                    continue
                x,p,n = [F(record[key+t]) for t in ('','err1','err2')]
                if x+n>0 and n<0<p:
                    row[j]=sorted(((x+n)**power,(x+p)**power))
            if len(row)>=2:
                key = (record['hostname'],record['pl_refname'].split('href=')[1].split()[0])
                tables[key].append((record['pl_name'],row))
    totals = Counter()
    maximum = 0
    for group in tables.values():
        if len(group)<2 or len(set(name for name,row in group))<len(group):
            continue
        rows = [row for name,row in group]
        r = sum(len(row)==3 for row in rows)+len(set(tuple(row) for row in rows if len(row)==2))
        ratios = {(i,j):min((row[i][1]/row[j][0] for row in rows if i in row and j in row),
                            default=None) for i,j in permutations(range(3),2)}
        def conflict(order):
            value = F(1)
            for i,j in zip(order,order[1:]+order[:1]):
                if ratios[i,j] is None:
                    return False
                value *= ratios[i,j]
            return value<1
        totals['tables']+=1
        totals['records']+=len(rows)
        if any(conflict(o) for o in permutations(range(3),2)):
            totals['pair failure']+=1
        else:
            maximum=max(r,maximum)
            totals['small' if r<=2 else 'large']+=1
            assert not any(conflict(o) for o in permutations(range(3),3))
    print(totals,'maximum among compatible tables',maximum)
    assert (totals['tables'],totals['records'],totals['pair failure'],
            totals['small'],totals['large'],maximum)==(466,1214,9,391,66,7)
