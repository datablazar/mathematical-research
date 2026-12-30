"""Check Corollary 5.2 at order two with outward-rounded integer arithmetic."""

from math import isqrt

S = 10**15


def bounds(n):
    # Twice the scaled deficit at c is
    # n^2 + (n-2c)*sqrt(n) - 2*sqrt(n*(n-1)*c*(n-c)).
    r = isqrt(n * S * S)
    t = n * (n - 1) * S * S
    best = second = None
    for c in range(2, n):
        a = n*n*S + (n - 2*c)*r - 2*isqrt(t*c*(n - c))
        item = (a, c)
        if best is None or item < best:
            second, best = best, item
        elif second is None or item < second:
            second = item
    value, c = best
    # Rounding both radicals down costs less than n+2 units in total.
    err = n + 2
    assert second is None or second[0] - value > 2*err
    left = (n + isqrt(n)) // 2
    assert c in (left, left + 1)
    assert (abs(value) <= err) == (isqrt(n)**2 == n)
    return value - err, value + err, c


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    count = 0
    for n in range(3, 3001):
        low, high, winner = bounds(n)
        count += n - 2
        if n in (37, 2917):
            assert low*100 > 21*2*S
            print(f"n={n}, c={winner}, scaled deficit in [{low}, {high}] / {2*S}")
    print(f"Checked {count} integer compositions at k=2 across 2998 degrees")
