"""Exact stress tests for the block argument of Paper 44, powers.tex."""

from fractions import Fraction as F
from math import comb, factorial, prod
from itertools import combinations, product
from functools import cache


@cache
def ordered(k):
    return sum(comb(k, j) * ordered(j) for j in range(k)) if k else 1


def majorant(k, t):
    return sum(comb(k, j) * ordered(k-j) * (1-t)**j for j in range(k+1))


def table(x, y, k):
    rows = [y]
    for j in range(1, k + 1):
        z = rows[-1]
        rows.append([(b - a) / (t - s) for a, b, t, s in zip(z, z[1:], x[j:], x)])
    return rows


def basis(x, j):
    return [prod((t - s for s in x[:j]), start=F(1)) for t in x]


def failures(d, n, k):
    return [j for j in range(1, k) if d[j][0] and 2 * abs(d[j][n]) > abs(d[j][0])]


def check(x, y, k, n):
    # The block ends at n+k. Every block here has width one.
    d = table(x, y, k)
    assert x[0] == 0 and x[n + k] == 1 and not failures(d, n, k)
    for j in range(1, k):
        v = sum(abs(a - b) for a, b in zip(d[j], d[j][1:]))
        assert max(map(abs, d[j])) <= 2 * v
        assert v <= (j + 1) * max(map(abs, d[j + 1]))
    assert abs(y[-1] - y[0]) <= 3 * max(map(abs, d[2]))
    assert abs(y[-1] - y[0]) <= 2 ** (k - 1) * factorial(k) * max(map(abs, d[k]))
    verify_sharp(x, y, d, k)
    return d


def verify_sharp(x, y, d, k):
    M = max(map(abs, d[k]))
    bound = table(x, [majorant(k, t) for t in x], k)
    for j in range(1, k+1):
        assert all(abs(a) <= (-1)**j*b*M for a, b in zip(d[j], bound[j]))
    assert abs(y[-1]-y[0]) <= ordered(k)*M


def sharp():
    # Work backwards. Adding c times x^j changes just the jth and lower rows.
    for k in range(2, 9):
        gap = None
        for m in (8, 16, 32, 64):
            e = F(1, 2**m)
            x = [i*e for i in range(k)] + [1-i*e for i in range(k, -1, -1)]
            y = [(-t)**k for t in x]
            for j in reversed(range(1, k)):
                row = table(x, y, j)[j]
                c = row[0]-2*row[k]
                y = [a+c*t**j for a, t in zip(y, x)]
            d = check(x, y, k, k)
            assert all(d[j][0] == 2*d[j][k] != 0 for j in range(1, k))
            assert all(failures(d, i, k) for i in range(1, k))
            assert all(t == (-1)**k for t in d[k])
            error = ordered(k) - abs(y[-1]-y[0])
            assert error > 0 and (gap is None or error < gap)
            gap = error
        assert gap < F(1, 10**9)
        print(f"k={k} ordered partitions={ordered(k)}, four first-stop tests passed")

    # Exhaustive signed data include zero initial differences and stops
    # before the final available index in the rows below order k.
    trials = zero = 0
    for k in (2, 3):
        for middle in combinations([F(1, 9), F(1, 4), F(2, 3), F(4, 5)], k+1):
            x = [F(0), *middle, F(1)]
            for tail in product((-1, 0, 1), repeat=len(x)-1):
                y = [F(0), *map(F, tail)]
                d = table(x, y, k)
                if failures(d, 2, k):
                    continue
                verify_sharp(x, y, d, k)
                zero += any(not row[0] and row[2] for row in d[1:k])
                trials += 1
    assert zero > 0
    print(f"{trials} admissible signed blocks, {zero} with a skipped zero")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for m in (4, 8, 16, 32):
        e = F(1, 2**m)
        x = [F(0), e, 1 - 2 * e, 1 - e, F(1)]
        y = [(4 - 7 * e) * t - t * t for t in x]
        d = check(x, y, 2, 2)
        assert failures(d, 1, 2) == [1]
        assert d[1][0] == 2 * d[1][2] and d[2] == [-1] * 3
        assert y[-1] - y[0] == 3 - 7 * e
        print(f"m={m} endpoint / (h^2 M_2) = {y[-1]}")

    sharp()
    saturated = broken = 0
    for k in range(2, 9):
        for p in (2, 3, 4):
            u = [F(i, 2 * k) ** p for i in range(2 * k + 1)]
            for x in (u, [1 - t for t in reversed(u)]):
                # Descending Newton coefficients set every inequality to equality.
                y = basis(x, k)
                for j in reversed(range(1, k)):
                    c = table(x, y, j)[j][k]
                    y = [s - 2 * c * t for s, t in zip(y, basis(x, j))]
                d = check(x, y, k, k)
                assert all(d[j][0] == 2 * d[j][k] != 0 for j in range(1, k))
                assert all(failures(d, i, k) for i in range(1, k))
                saturated += 1

                # Omit just one lower-order check. The top differences stay one.
                for j in range(1, k):
                    z = basis(x, j)
                    c = 3 ** (k - 1) * factorial(k) / z[k + 1]
                    y = [s + c * t for s, t in zip(basis(x, k), z)]
                    d = table(x, y, k)
                    assert all(failures(d, i, k) == [j] for i in range(1, k + 1))
                    assert d[k] == [1] * (k + 1)
                    assert all(
                        abs(y[i + k] - y[0])
                        > 3 ** (k - 1) * factorial(k) * x[i + k] ** k
                        for i in range(1, k + 1)
                    )
                    broken += 1
    print(f"{saturated} simultaneous equalities, {broken} single-condition failures")


if __name__ == "__main__":
    main()
