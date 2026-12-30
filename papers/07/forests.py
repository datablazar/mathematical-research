"""Compare the forest law with exact volumes of penalty trajectories.

We clip in the coordinates y = 2 A (x - h0), without using the forest
parametrisation of the Voronoi cell. The other calculation enumerates
edge sets and root choices. All volumes and probabilities are rational.
"""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product, permutations
import json
from math import factorial, prod


def det(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum(
        (-1) ** i * x * det([v[:i] + v[i + 1 :] for v in rows[1:]])
        for i, x in enumerate(rows[0])
        if x
    )


def clip(vertices, normal, rhs, label):
    """Intersect a full-dimensional polytope with normal dot y <= rhs."""
    if not vertices:
        return {}
    dist = {x: sum(a * b for a, b in zip(normal, x)) - rhs for x in vertices}
    if max(dist.values()) <= 0:
        return vertices
    if min(dist.values()) >= 0:
        return {}
    out = {
        x: faces | ({label} if dist[x] == 0 else set())
        for x, faces in vertices.items()
        if dist[x] <= 0
    }
    for x, dx in dist.items():
        if dx >= 0:
            continue
        for y, dy in dist.items():
            if dy <= 0:
                continue
            both = vertices[x] & vertices[y]
            # An edge is the common face with exactly two vertices.
            if len(both) < len(x) - 1 or any(
                both <= v for z, v in vertices.items() if z not in (x, y)
            ):
                continue
            cut = tuple((a * dy - b * dx) / (dy - dx) for a, b in zip(x, y))
            out[cut] = both | {label}
    return out


def pull(vertices, face):
    x = min(face)
    if len(face) == 1:
        yield (x,)
        return
    cuts = {
        frozenset(y for y in face if i in vertices[y])
        for y in face
        for i in vertices[y] - vertices[x]
    }
    for side in cuts:
        if not any(side < other for other in cuts):
            for tri in pull(vertices, side):
                yield (x, *tri)


def volume(vertices):
    if not vertices:
        return F(0)
    n = len(next(iter(vertices)))

    total = F(0)
    for x, *others in pull(vertices, frozenset(vertices)):
        assert len(others) == n
        total += abs(det([[u - v for u, v in zip(y, x)] for y in others]))
    return total / factorial(n)


def trajectories(A):
    """Walk the lower envelope by testing the first tie with every positive subset."""
    n = len(A)
    full = frozenset(range(n))
    vertices = {
        tuple(F(s * A[i][i]) for i, s in enumerate(signs)): {
            (i, s) for i, s in enumerate(signs)
        }
        for signs in product((-1, 1), repeat=n)
    }
    sets = [frozenset(j) for k in range(1, n + 1) for j in combinations(range(n), k)]
    indicator = {J: tuple(int(i in J) for i in range(n)) for J in sets}
    cost = {J: sum(A[i][j] for i in J for j in J) for J in sets}
    label = 0
    for J in sets:
        for sign in (-1, 1):
            normal = [sign * a for a in indicator[J]]
            vertices = clip(vertices, normal, cost[J], label)
            label += 1
    initial = volume(vertices)
    assert initial == 2**n * det(A)
    distribution = {}
    anchored = defaultdict(F)
    rho = sum(A[0])

    def visit(parts, used, P):
        nonlocal label
        if used == full:
            distribution[parts] = volume(P) / initial
            # Independently clip by the integer part of the initial total
            # displacement, instead of invoking random rotation.
            word = "".join("1" + "0" * (len(g) - 1) for g in parts)
            total = F()
            for shift in range(-(n + 1) // 2, n // 2 + 1):
                Q = clip(P, [-1] * n, -2 * rho * shift, label)
                Q = clip(Q, [1] * n, 2 * rho * (shift + 1), label + 1)
                label += 2
                p = volume(Q) / initial
                if p:
                    total += p
                    j = shift % n
                    anchored[word[j:] + word[:j]] += p
            assert total == distribution[parts]
            return
        q = {J: cost[J] + 2 * sum(A[i][j] for i in J for j in used) for J in sets}
        for J in sets:
            if J & used:
                continue
            Q = P
            for K in sets:
                if J == K:
                    continue
                # Compare (q[J]-y[J])/|J| and (q[K]-y[K])/|K|.
                a = [
                    len(J) * v - len(K) * u for u, v in zip(indicator[J], indicator[K])
                ]
                Q = clip(Q, a, len(J) * q[K] - len(K) * q[J], label)
                label += 1
                if not Q:
                    break
            if Q:
                visit(parts + (J,), used | J, Q)

    visit((), frozenset(), vertices)
    assert sum(distribution.values()) == 1
    return distribution, dict(anchored)


def forest_model(A):
    n = len(A)
    edges = [(i, j, -A[i][j]) for i, j in combinations(range(n), 2) if A[i][j]]
    rho = sum(A[0])
    assert all(sum(row) == rho for row in A)
    result = defaultdict(F)
    for flags in product((0, 1), repeat=len(edges)):
        parts = [frozenset([i]) for i in range(n)]
        weight = 1
        for (i, j, b), flag in zip(edges, flags):
            if flag:
                left, right = (next(g for g in parts if v in g) for v in (i, j))
                if left == right:
                    break
                weight *= b
                parts.remove(left)
                parts.remove(right)
                parts.append(left | right)
        else:
            weight *= prod(rho * len(g) for g in parts)
            for order in permutations(parts):
                result[order] += F(weight, factorial(len(parts)) * det(A))
    assert sum(result.values()) == 1
    return dict(result)


def flux(A, law, missed):
    """Compare a projected-cell boundary integral with the forest pair formula."""
    n = len(A)
    k = n - 1
    vertices = {
        tuple(F(s * 10) for s in signs): {(i, s) for i, s in enumerate(signs)}
        for signs in product((-1, 1), repeat=k)
    }
    forms = []
    for s in range(1, n + 1):
        for C in combinations(range(n), s):
            y = [F(sum(A[j][i] for j in C), s) for i in range(n)]
            forms.append(([2 * (a - y[-1]) for a in y[:-1]], sum(y[i] for i in C)))
    for label, ((x, c), (y, d)) in enumerate(product(forms, repeat=2)):
        vertices = clip(vertices, [a - b for a, b in zip(x, y)], c + d, label)
    assert all(max(map(abs, v)) < 10 for v in vertices)
    assert volume(vertices) == 1 - missed
    faces = {
        frozenset(v for v in vertices if label in vertices[v])
        for label in set().union(*vertices.values())
    }
    facets = [f for f in faces if not any(f < g for g in faces)]
    # Two zero-sum directions. The second one is a rational multiple
    # of the actual leading drift at orders two and three.
    answer = []
    for a in ([1] + [-1] + [0] * (n - 2), [n - 1 - 2 * i for i in range(n)]):
        boundary = F(0)
        for face in facets:
            for x, *others in pull(vertices, face):
                assert len(others) == k - 1
                rows = [[r - s for r, s in zip(y, x)] for y in others] + [a[:-1]]
                boundary += F(abs(det(rows)), factorial(k - 1))
        y = [sum(c * t for c, t in zip(row, a)) for row in A]

        def avg(C):
            return F(sum(y[i] for i in C), len(C))

        pairs = sum(
            p * sum(abs(avg(C) - avg(D)) for C, D in combinations(order, 2))
            for order, p in law.items()
        )
        assert n * boundary == 2 * pairs / sum(A[0])
        answer.append(str(n * boundary))
    return answer


def run(name, A):
    observed, anchored = trajectories(A)
    predicted = forest_model(A)
    assert observed == predicted
    words = defaultdict(F)
    for order, p in observed.items():
        word = "".join("1" + "0" * (len(g) - 1) for g in order)
        for i in range(len(A)):
            words[word[i:] + word[:i]] += p / len(A)
    assert anchored == words
    missed = sum(p for w, p in words.items() if w[0] == "0")
    return dict(
        graph=name,
        orders=len(observed),
        skipped=str(missed),
        flux_coefficients=flux(A, predicted, missed),
        words={key: str(words[key]) for key in sorted(words)},
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    # Positive scaling does not affect the skip law. Use 2 W2 and 96 W3.
    w2 = [[7, -1], [-1, 7]]
    w3 = [
        [128 + 108 * a * b + 243 * c * d for b, d in ((1, 1), (-2, 0), (1, -1))]
        for a, c in ((1, 1), (-2, 0), (1, -1))
    ]
    path = [[3, -1, 0, 0], [-1, 6, -3, 0], [0, -3, 7, -2], [0, 0, -2, 4]]
    complete = [[9, -2, -1, -3], [-2, 10, -4, -1], [-1, -4, 10, -2], [-3, -1, -2, 9]]
    cases = [
        run("order two", w2),
        run("order three", w3),
        run("path", path),
        run("complete", complete),
        run(
            "disconnected", [[4, -1, 0, 0], [-1, 4, 0, 0], [0, 0, 5, -2], [0, 0, -2, 5]]
        ),
    ]
    assert [case["skipped"] for case in cases[:2]] == ["1/8", "50/243"]
    print(json.dumps(cases, indent=2))
