"""Exact finite checks for field.tex, using the standard library only.

The checks exercise the dyadic construction. None approximates an oracle,
proves Martin-Löf randomness, or substitutes for the infinite argument.
"""

from fractions import Fraction as Q
from random import Random


def prefix_cells(units):
    """Maximal dyadic cells of [0, units) on an integer grid."""
    left = 0
    for n in reversed(range(units.bit_length())):
        width = 1 << n
        if units & width:
            yield left, left + width
            left += width


def truncation(value, depth):
    return Q(value * (1 << depth) // 1, 1 << depth)


def rational_cells(value):
    """Dyadic cells for a nonnegative dyadic value <= 1."""
    grid = value.denominator
    assert grid & (grid - 1) == 0
    for left, right in prefix_cells(value.numerator):
        yield Q(left, grid), Q(right, grid)


def total_variation(data):
    return sum(abs(a - b) for a, b in zip(data, data[1:]))


def finite_partitions(depth=8):
    size = 1 << depth
    partitions = [list(prefix_cells(i)) for i in range(size + 1)]
    pairs = 0
    for j, larger in enumerate(partitions):
        assert sum(v - u for u, v in larger) == j
        for u, v in larger:
            assert u % (v - u) == 0
            assert (v - u) & (v - u - 1) == 0
            width = v - u
            assert u - u % (2 * width) + 2 * width > j
        for i in range(j):
            for u, v in partitions[i]:
                assert sum(a <= u < v <= b for a, b in larger) == 1
            pairs += 1
    return pairs


def bounded_variation(depth=8, trials=14):
    """Check Jensen coarsening on every prefix of each test path."""
    size = 1 << depth
    runs = 0
    rng = Random(1031)
    for trial in range(trials):
        if trial == 0:
            slopes = [(Q(1, 4), -2) if t % 2 else (Q(2), 2)
                      for t in range(size)]
        elif trial == 1:
            slopes = [(Q(1, 4), 2) if t < size // 2 else (Q(2), -2)
                      for t in range(size)]
        else:
            slopes = [(Q(rng.randrange(1, 9), 4), Q(rng.randrange(-8, 9), 4))
                      for _ in range(size)]
        prefix = [(Q(0), Q(0))]
        for x, y in slopes:
            a, b = prefix[-1]
            prefix.append((a + x, b + y))

        def values(end):
            result = [Q(0)] * 6
            for u, v in prefix_cells(end):
                x, y = [(j - i) / (v - u)
                        for i, j in zip(prefix[u], prefix[v])]
                assert Q(1, 4) <= x <= 2 and -2 <= y <= 2
                outputs = [8 - x*x - y*y, 1/x, abs(y), x*x, x*y, abs(y) - x*x]
                for i, val in enumerate(outputs):
                    result[i] += Q(v - u, size) * val
            return result

        paths = list(zip(*(values(i) for i in range(size + 1))))
        assert all(a <= b for a, b in zip(paths[0], paths[0][1:]))
        for j, ceiling in ((1, 4), (2, 2), (3, 4)):
            assert all(b - a <= Q(ceiling, size)
                       for a, b in zip(paths[j], paths[j][1:]))
            assert total_variation(paths[j]) <= 2 * ceiling
        # xy = ((x+y)/2)^2 - ((x-y)/2)^2, both summands <= 4.
        assert total_variation(paths[4]) <= 16
        assert total_variation(paths[5]) <= 12
        # No dependence on exact values. Stress the extreme rounding errors.
        for path in paths:
            perturbed = [v + Q((-1)**s, size) for s, v in enumerate(path[:-1])]
            assert total_variation(perturbed) <= total_variation(path) + 2
            runs += 1
    return runs


def tail_slope_tests():
    """Arbitrary zero runs and endpoint rounding in two coordinates."""
    cases = 0
    for target in [Q(1, 3), Q(16, 17), Q(123, 257),
                   Q(1, 2) + Q(1, 3 * (1 << 35)),
                   Q(3, 4) - Q(1, 3 * (1 << 38))]:
        # F_1(z) = 2z + (B-z)^2/4, F_2(z) = z/3 - (B-z)^2/2.
        # The limiting slopes are (2, 1/3). h(u,v)=uv.
        def slopes(a, b):
            distance = 2 * target - a - b
            return 2 - distance / 4, Q(1, 3) + distance / 2

        def product(a, b):
            x, y = slopes(a, b)
            return x * y

        def integral(begin, end):
            # Here begin is a prefix truncation retained by end.
            cells = list(rational_cells(end))
            assert [(a,b) for a,b in cells if b <= begin] == list(rational_cells(begin))
            return sum(((b-a)*product(a,b) for a,b in cells if a >= begin), Q(0))

        for n in range(2, 60):
            t = truncation(target, n)
            if not t:
                continue
            width = target - t
            # Deliberately insert a crossing not aligned with t.
            fine_depth = n + 10
            while Q(1, 1 << fine_depth) > width*width / 100:
                fine_depth += 1
            step = Q(1, 1 << fine_depth)
            before, after = t - step, t + step
            assert before < t < after < target
            end = truncation(target, fine_depth + 5)
            assert end >= after
            for a, b in rational_cells(end):
                if a >= t:
                    assert target - a < 2 * (b - a)
                    x, y = slopes(a, b)
                    assert abs(x - 2) <= width / 2
                    assert abs(y - Q(1, 3)) <= width
                    assert abs(product(a, b) - Q(2, 3)) <= 3 * width
            for error in [-step, step]:
                numerator = integral(t, end) - integral(t, after) - error
                denominator = target - after
                estimate = numerator / denominator
                # Omitted target tail has length <= step/32, and |h|<= 3.
                assert abs(estimate - Q(2, 3)) <= 4*width
                cases += 1
    return cases


def near_boundary_failure():
    """Why differentiating U_h as an ordinary function is unsafe.

    Take B = sum_j 2^(-4^j), j>=1, F(z)=z^2, h(u)=u^2.
    Immediately left of a truncation t the prior full cell re-splits.
    Its first Jensen gap dominates the entire very short tail.
    """
    results = []
    for depth in [4, 16, 64]:
        w = Q(1, 1 << depth)
        gap = w**3 / 4
        r = w**4
        # The omitted portion of the old cell is r, and B-t < 2r.
        # Directly sum the exact rational refinements relative to that cell.
        # The starting point of the old cell is t-w.
        t = sum((Q(1, 1 << k) for k in (4, 16, 64) if k <= depth), Q(0))
        z = t - r
        old = w * (2*t - w)**2
        refined = sum((b-a)*(a+b)**2 for a,b in rational_cells(z) if a >= t-w)
        assert refined - old >= gap - 4*r
        if depth >= 16:
            assert refined - old - 8*r > 0
            magnitude = (refined - old - 8*r) / (3*r)
            results.append((depth, magnitude.numerator // magnitude.denominator))
    return results


if __name__ == "__main__":
    print("dyadic prefix pairs", finite_partitions())
    print("variation and rounding paths", bounded_variation())
    print("two-dimensional offset crossing tests", tail_slope_tests())
    print("lower bounds for negative ordinary secant magnitudes", near_boundary_failure())
