"""Finite checks for Random spanning forests and skipped totals. Python 3."""
from bisect import bisect
from collections import Counter
from fractions import Fraction as F
from itertools import accumulate, product
from math import cos, factorial, fsum, pi
from random import Random
from statistics import median


def words(b):
    """Sweep the fibre x=(-bu,u) modulo 1 for ell=(1,b), A=((2,-1),(-1,3))."""
    # At total j use the lift h=(j,0). Other lifts translate u by integers.
    # Intersect all lower and upper price bounds, eliminating price exactly.
    intervals = []
    for j in range(1 + b):
        lower, upper = [], []
        for x, y in [(1, 0), (0, 1), (1, 1)]:
            v, w = 2*x-y, 3*y-x
            q, d = F(v*x+w*y, 2), x+b*y
            for bounds, sign in [(lower, -1), (upper, 1)]:
                bounds.append(((v*j + sign*q)/d, F(v*b-w, d)))
        lo, hi = [], []
        for (p, a), (q, c) in product(lower, upper):
            if a == c:
                assert p <= q
            else:
                (lo if a < c else hi).append((q-p)/(a-c))
        intervals.append((max(lo), min(hi)))
    cuts = sorted({0, 1} | {z % 1 for pair in intervals for z in pair})
    law = Counter()
    for left, right in zip(cuts, cuts[1:]):
        u = (left+right)/2
        law[tuple((u-lo) % 1 < hi-lo for lo, hi in intervals)] += right-left
    return law


def recovery():
    """Verify the lower-bound family and its response by rational arithmetic."""
    for k in (2, 3, 5):
        for t, gamma in product([F(1, 100), F(1, 400)], [0, F(1, 4), 1]):
            u = (1-k*t)/k**2
            w = [F(gamma, 2*k), -F(gamma, 2*k)] + [0]*(k-2)
            den = 1-t*k*k*sum(x*x for x in w)
            ix = range(k)
            G = [[u+t*((i == j)+w[i]+w[j]) for j in ix] for i in ix]
            A = [[((i == j)-F(1, k))/t+(1-k*w[i])*(1-k*w[j])/den
                  for j in ix] for i in ix]
            assert sum(map(sum, G)) == 1 and min(map(sum, A)) > 0
            for i, j in product(ix, repeat=2):
                assert i == j or A[i][j] < 0
                assert sum(A[i][h]*G[h][j] for h in ix) == (i == j)
            T = sum(G[i][i] for i in ix)
            r = 2*T-1 if k == 2 else min(
                G[i][i]-2*T*sum(G[i])+T*T for i in range(k-1))
            assert r >= t/3
            for ell in product((1, 2), repeat=k):
                s, q = sum(ell), sum(x*x for x in ell)
                z = sum(w[i]*ell[i] for i in ix)
                p = sum(G[i][i]*ell[i] for i in ix) / sum(
                    G[i][j]*ell[i]*ell[j] for i, j in product(ix, repeat=2))
                assert p-F(1, s) == t*(s*s-q)/(s*(u*s*s+t*q+2*t*s*z))


def integral():
    """Rational upper sum for the logarithmic integral in Appendix A."""
    n = 256
    bound = 6*n
    for j in range(1, n):
        y = 1-F(j, n)
        z = F(314159, 200000)*y
        b = sum((-1)**a*z**(2*a+1)/factorial(2*a+1) for a in range(6))
        assert b > y
        bound *= b*b/(b*b-y*y)
    assert bound < F(2718, 1000)**253


def simulate(k=200, trials=6000):
    """Wilson walks to ground k. Floating point illustration only."""
    uniform = Random(7007).random
    rows = [[cos(pi*s*(i+0.5)/k) for s in range(1, k)] for i in range(k)]
    eig = [2/(k+1)*(cos(pi*s/(2*k))/(1-s/k))**2 for s in range(1, k)]
    cdfs = []
    for i, row in enumerate(rows):
        weights = [0.0 if i == j else -1/k-fsum(
            a*b*c for a, b, c in zip(row, other, eig))
            for j, other in enumerate(rows)]
        assert min(weights) >= 0
        cdfs.append(list(accumulate(weights + [1.0])))
    runs = []
    for _ in range(trials):
        label = [-1]*k + [k]
        arrow = [None]*k
        sizes = [0]*k
        for start in range(k):
            if label[start] >= 0:
                continue
            v = start
            while label[v] < 0:
                cdf = cdfs[v]
                arrow[v] = bisect(cdf, uniform()*cdf[-1])
                v = arrow[v]
            group = start if v == k else label[v]
            # Following final exits automatically erases the loops.
            v = start
            while label[v] < 0:
                label[v] = group
                sizes[group] += 1
                v = arrow[v]
        assert sum(sizes) == k
        runs.append(max(sizes)-1)
    return median(runs)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run these checks")
    matched = words(2)
    assert len(matched) == 6 and sum(matched.values()) == 1
    assert all(p == {1: F(1, 5), 2: F(2, 15)}[sum(word)]
               for word, p in matched.items())
    assert sum(p for word, p in words(1).items() if word[0]) == F(5, 7)
    recovery()
    integral()
    print("Exact word, recovery and integral checks passed.")
    print("Median longest run at 200 sites in 6000 simulations:", simulate())
