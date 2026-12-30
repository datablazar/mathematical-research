"""Exact interval selections on finite data, slope and cubic checks."""
from fractions import Fraction as F
from itertools import product, combinations
import json


def gap(a, b):
    return max(F(0), a[0] - b[1], b[0] - a[1])


def select(samples, A, B):
    """Start with a singleton at B and intersect repeated intervals."""
    I = {B: (A, A)}
    for i, q, p in samples:
        r = F(1, 2**i)
        l, h = I.get(q, (p - r, p + r))
        I[q] = max(l, p - r), min(h, p + r)
    assert all(l <= h for l, h in I.values())
    slopes = {(s, t): gap(I[s], I[t]) / (t - s)
              for s, t in combinations(sorted(I), 2)}
    assert max(slopes.values(), default=0) <= 1

    def height(t):
        return 4 * max((d for (s, u), d in slopes.items()
                        if max(abs(s - B), abs(u - B)) <= 2 * abs(t - B)),
                       default=F(0))

    grid = sorted(set(I) | {B + a * (x - B) / 2 for a in (-1, 1) for x in I})
    H = {grid[0]: F(0)}
    for s, t in zip(grid, grid[1:]):
        H[t] = H[s] + (t - s) * height((s + t) / 2)
    y = {s: max(I[t][0] - abs(H[s] - H[t]) for t in I) for s in I}
    assert y[B] == A
    assert all(abs(y[q] - p) <= F(1, 2**i) for i, q, p in samples)
    for s, t in slopes:
        assert gap(I[s], I[t]) <= H[t] - H[s]
        assert abs(y[s] - y[t]) <= H[t] - H[s]
    return len(slopes), sum(d > 0 for d in slopes.values()), len(samples) + 1 - len(I)


def selections():
    count = gaps = repeats = 0
    for j, shift, sign in product(range(4, 13), (-3, 0, 5), (-1, 1)):
        A, B = F(shift, 3), F(shift, 7)
        samples = []
        for i, k in enumerate([0, 1, -1, 1, 3, 2, -3, 2, 0, -2], 2 * j + 7):
            x = F(k, 2**j)
            p = A + sign * x**2 + F((-1)**i, 2**(i + 1))
            samples.append((i, B + x, p))
        c, g, r = select(samples, A, B)
        count += c
        gaps += g
        repeats += r
    assert gaps and repeats
    unsafe = ([(5, F(0), F(1))],
              [(6, F(1), F(1)), (7, F(1), F(2))],
              [(9, F(1, 2), F(2))])
    rejected = 0
    for samples in unsafe:
        try:
            select(samples, F(0), F(0))
        except AssertionError:
            rejected += 1
    assert rejected == len(unsafe)
    return dict(pairs=count, positive_gaps=gaps, repeated_arguments=repeats,
                inconsistent_or_steep_controls=rejected)


def scales():
    # This tests proposed sequences. Their limits have other good witnesses.
    for j in range(2, 82):
        x, i = F(1, 2**j), 4 * j
        q, p = x + x**3, x**2
        assert p / (q + F(1, 2**(i + 1))) < x
        assert p / (q - x + F(3, 2**(i + 1))) > 1 / (2 * x)
    return 80


def small_constants():
    """Test greedy thinning, cone projection and the local error bound.

    Each scale has two nearly coincident arguments with incompatible
    ordinates, followed by compatible repeated arguments.  All points
    individually pass the small endpoint-ratio test.
    """
    retained = discarded = tested = incompatible = clipped = 0
    for shift, exponent, sign in product((-2, 0, 3), (2, 4, 6), (-1, 1)):
        A, B, eta = F(shift, 3), F(shift, 7), F(1, 2**exponent)
        samples = []
        for level in range(1, 11):
            z = F((-1)**level, 2**level)
            a = sign * eta * z / (level+1)
            start = 8*level + exponent
            for j, (x, y) in enumerate(((z, a), (z*F(129, 128), -a),
                                         (z, a), (F(0), F(0)))):
                r = F(1, 2**(start+j))
                rho = abs(y) / (abs(x)+r)
                assert rho < eta
                samples.append((B+x, A+y, r, rho))

        keep = []
        for point in samples:
            q, p, r, _ = point
            if all(abs(p-b) < 2*eta*abs(q-a)+u for a, b, u, _ in keep):
                keep.append(point)
            else:
                discarded += 1
        retained += len(keep)
        # Omitting the thinning produces impossible sample constraints.
        assert any(abs(p-b) > 2*eta*abs(q-a)+r+u
                   for (q, p, r, _), (a, b, u, _) in combinations(samples, 2))
        incompatible += 1

        grid = sorted({B + t*(q-B) for q, _, _, _ in samples
                       for t in (F(0), F(1, 4), F(3, 4), F(1), F(5, 4))})
        values = {}
        for x in grid:
            lo = max(p-r-2*eta*abs(x-q) for q, p, r, _ in keep)
            hi = min(p+r+2*eta*abs(x-q) for q, p, r, _ in keep)
            assert lo <= hi
            values[x] = min(hi, max(A, lo))
            clipped += values[x] != A
            local = max((rho for q, _, _, rho in keep
                         if 0 < abs(q-B) <= 2*abs(x-B)), default=F(0))
            assert abs(values[x]-A) <= 2*abs(x-B)*local
            tested += 1
        assert values[B] == A
        assert all(abs(values[q]-p) <= r for q, p, r, _ in keep)
        assert all(abs(values[x]-values[y]) <= 2*eta*(y-x)
                   for x, y in zip(grid, grid[1:]))
    assert discarded and clipped
    return dict(retained=retained, discarded=discarded, tested=tested,
                nonconstant_values=clipped, incompatible_without_thinning=incompatible)


def cubics():
    count = 0
    for a, b in product(range(-4, 5), repeat=2):
        for j in range(33):
            t = F(j, 32)
            value = a * t + (b - a) * t**2 * (t - 1)
            slope = a + (b - a) * (3 * t**2 - 2 * t)
            if not j:
                assert value == 0 and slope == a
            if j == 32:
                assert value == a and slope == b
            assert abs(slope - a) <= abs(b - a)
            h = 3 * t**2 - 2 * t**3
            assert 0 <= h <= 2 * t and 0 <= 1 - h <= 2 * (1 - t)
            assert 0 <= 6 * t * (1 - t) <= F(3, 2)
            count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimization flags.")
    print(json.dumps(dict(selection=selections(), pointwise_pairs=scales(),
                          small_constants=small_constants(),
                          cubic_samples=cubics()), indent=2))
