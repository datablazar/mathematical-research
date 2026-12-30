"""Exact checks of the bracket law and sampling obstruction.

Clip price ties in the centre coordinates and enumerate actual
two-component forests independently. A third calculation treats
the observed probabilities as linear equations on the inverse.
"""

import json
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import gcd, prod

from forests import clip, volume


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def at_tie(A, ell, S, j):
    """Volume of centres for which 0 and S tie optimally.

    Put ell dot v = j, where v is the centre relative to the lower
    site. Eliminate the last coordinate and then eliminate the price
    by equality of the costs of 0 and S. Projecting the phase lattice
    onto the remaining coordinates gives index ell[-1].
    """
    k = len(A)
    B = F(20)
    vertices = {
        tuple(B * s for s in signs): set(enumerate(signs))
        for signs in product((-1, 1), repeat=k-1)
    }
    AS = [dot(row, S) for row in A]
    d = dot(ell, S)
    for z in product(range(-2, 3), repeat=k):
        if not any(z) or z == S:
            continue
        Az = [dot(row, z) for row in A]
        factor = F(dot(ell, z), d)
        b = [2 * (a - factor * c) for a, c in zip(Az, AS)]
        rhs = dot(z, Az) - factor * dot(S, AS) - b[-1] * j / ell[-1]
        normal = [x - b[-1] * h / ell[-1] for x, h in zip(b[:-1], ell[:-1])]
        vertices = clip(vertices, normal, rhs, ("z", z))
        if not vertices:
            return F(0)
    assert all(abs(a) < B for x in vertices for a in x)
    return volume(vertices) / ell[-1]


def forest_weights(A):
    k = len(A)
    edges = [(i, k, sum(A[i])) for i in range(k)]
    edges += [(i, j, -A[i][j]) for i, j in combinations(range(k), 2) if A[i][j]]
    result = {}
    for Fset in combinations(edges, k-1):
        colour = list(range(k+1))
        for i, j, _ in Fset:
            if colour[i] == colour[j]:
                break
            colour = [colour[i] if x == colour[j] else x for x in colour]
        else:
            S = tuple(int(a != colour[-1]) for a in colour[:-1])
            result[S] = result.get(S, 0) + prod(b for _, _, b in Fset)
    return result


def solve(A, Y):
    X = [[F(x) for x in row + y] for row, y in zip(A, Y, strict=True)]
    n = len(X)
    for i in range(n):
        j = next(j for j in range(i, n) if X[j][i])
        X[i], X[j] = X[j], X[i]
        X[i] = [t / X[i][i] for t in X[i]]
        for j in range(n):
            if i != j and X[j][i]:
                X[j] = [a - X[j][i] * b for a, b in zip(X[j], X[i])]
    return [row[n:] for row in X]


def inverse(A):
    ids = range(len(A))
    return solve(A, [[int(i == j) for j in ids] for i in ids])


def success(G, ell):
    return sum(l * row[i] for i, (l, row) in enumerate(zip(ell, G))) / sum(
        l * dot(row, ell) for l, row in zip(ell, G)
    )


def design(k):
    yield (1,) * k
    for i in range(k - 1):
        yield tuple(1 + (j == i) for j in range(k))
        if k > 2:
            yield tuple(2 - (j == i) for j in range(k))
    for i, j in list(combinations(range(k - 1), 2))[1:]:
        yield tuple(1 + (a in (i, j)) for a in range(k))


def recover(k, data):
    pairs = list(combinations_with_replacement(range(k), 2))
    assert len(data) == len(pairs)-1
    matrix = [[1 if i == j else 2 for i, j in pairs]]
    for ell, p in data.items():
        assert gcd(*ell) == 1
        matrix.append([
            p * ell[i]**2 - ell[i] if i == j else 2 * p * ell[i] * ell[j]
            for i, j in pairs
        ])
    values = solve(matrix, [[1]] + [[0]] * len(data))
    return {(i, j): val for (i, j), (val,) in zip(pairs, values)}


def check(A, geometric):
    k = len(A)
    G = inverse(A)
    trials = list(design(k))
    answers = {ell: success(G, ell) for ell in trials}
    counts = 0
    if geometric:
        trees = forest_weights(A)
        for ell in trials + [tuple(range(2, 2+k))]:
            norm = sum(w * dot(S, ell)**2 for S, w in trees.items())
            passed = total = F(0)
            for S in product((0, 1), repeat=k):
                d = dot(ell, S)
                for j in range(d):
                    observed = at_tie(A, ell, S, j)
                    assert observed == F(d * trees.get(S, 0), norm)
                    counts += 1
                    total += observed
                    if not j:
                        passed += observed
            assert total == 1 and passed == success(G, ell)
            if ell in answers:
                answers[ell] = passed
    recovered = recover(k, answers)
    C = sum(map(sum, G))
    assert all(G[i][j] == C * x for (i, j), x in recovered.items())
    return dict(k=k, brackets=counts, probabilities=len(answers))


def near_boundary(k, t):
    """Two targets separated by t/k but all answers differing by O(t^2)."""
    ids = range(k)
    def target(b):
        w = [b * F(int(i == 0) - int(i == 1), 2*k) for i in ids]
        u = (1-k*t) / k**2
        G = [[u + t * ((i == j) + w[i] + w[j]) for j in ids] for i in ids]
        A = inverse(G)
        assert sum(map(sum, G)) == 1 and min(map(sum, A)) > 0
        assert all(A[i][j] < 0 for i, j in combinations(ids, 2))
        return G

    G, H = target(0), target(1)
    assert max(abs(G[i][j] - H[i][j]) for i in ids for j in ids) == t/k
    ell_list = list(design(k)) + [tuple(1001 + 257*i for i in ids)]
    delta = max(abs(success(G, el) - success(H, el)) for el in ell_list)
    assert F(1, 100) <= delta / t**2 <= 2*k**2
    rounded_equal = all(
        round(success(G, el), 8) == round(success(H, el), 8) for el in design(k)
    )
    assert rounded_equal == (t <= F(1, 65536))
    return dict(k=k, gap=str(t/k), max_difference=str(delta), same_8dp=rounded_equal)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    result = [check(A, True) for A in [
        [[4, -1], [-1, 2]],
        [[4, 0], [0, 7]],
        [[4, -1, -2], [-1, 5, -1], [-2, -1, 9]],
        [[2, -1, 0], [-1, 5, 0], [0, 0, 1]],
    ]]
    for k in range(4, 11):
        for j in (0, 1):
            A = [[-((3*a*b + a + b + 1) % 5) * j if a != b else 0
                  for a in range(k)] for b in range(k)]
            for i, row in enumerate(A):
                row[i] = 1 + i**2 - sum(row)
            result.append(check(A, False))
    gaps = [near_boundary(k, F(1, 2**h)) for k in (2, 3, 7) for h in (8, 16, 32)]
    print(json.dumps(dict(experiments=result, perturbations=gaps), indent=2))
