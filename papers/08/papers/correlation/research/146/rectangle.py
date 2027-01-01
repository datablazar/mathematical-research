"""Sharp attainable Pearson endpoints for k new pairs in one common rectangle.

Run from the project root with python3 -B research/146/rectangle.py for an example.
"""

from dataclasses import dataclass
from fractions import Fraction as Q

from quadratic import Radical, root, sign


def rational(x):
    if not isinstance(x, (int, str, Q)):
        raise TypeError("Use integers, fractions or exact decimal strings")
    return Q(x)


def interval(pair):
    a, b = map(rational, pair)
    if b < a:
        raise ValueError("Reversed interval")
    return a, b


@dataclass(frozen=True)
class Endpoint:
    # Signed square orders correlations strictly without extracting the final root.
    signed_square: Q | Radical
    # Triples of (multiplicity, abscissa, ordinate) for the ADDED points.
    witness: tuple
    branch: str


def statistics(points):
    """Raw moments n,sx,sy,sxx,syy,sxy for a finite sample."""
    n = 0
    sx = sy = xx = yy = xy = Q(0)
    for x, y in points:
        x, y = map(rational, (x, y))
        n += 1
        sx += x
        sy += y
        xx += x * x
        yy += y * y
        xy += x * y
    return n, sx, sy, xx, yy, xy


def matmul(A, B):
    return tuple(tuple(a * x + b * y for x, y in zip(*B, strict=True)) for a, b in A)


def solve(A, B):
    """Solve A L = B with 2 by 2 positive definite A."""
    (a, b), (c, d) = A
    det = a * d - b * c
    assert det > 0
    return matmul(((d / det, -b / det), (-c / det, a / det)), B)


def lines(A, B, C, xlim, ylim):
    """Return the positive interior two-edge candidate, if any.

    Optimise (1,u) B (1,v)^t under the A and C norms. The argument in
    mathematics.md permits discarding smaller eigenvalues and singular limits.
    """
    S = solve(C, tuple(zip(*B, strict=True)))
    (a, b), (c, d) = matmul(solve(A, B), S)
    disc = (a - d) * (a - d) + 4 * b * c
    r2 = (a + d + root(disc)) / 2
    if r2 <= 0:
        return None
    (e, f), (g, h) = S
    if not disc:
        assert a == d and b == c == 0
        # S(1,u) must point in a feasible direction with positive first entry.
        xl, xh = xlim
        yl, yh = ylim
        for z, w in [(e, f), (g - yl * e, h - yl * f), (yh * e - g, yh * f - h)]:
            if w > 0:
                xl = max(xl, -z / w)
            elif w < 0:
                xh = min(xh, -z / w)
            elif z < 0:
                return None
        if xl > xh:
            return None
        u = xl
    elif b:
        u = (r2 - a) / b
    elif r2 != d:
        u = c / (r2 - d)
    else:
        return None
    if not xlim[0] <= u <= xlim[1] or e + f * u <= 0:
        return None
    v = (g + h * u) / (e + f * u)
    if not ylim[0] <= v <= ylim[1]:
        return None
    assert a + b * u == r2 and c + d * u == r2 * u
    return u, v, r2


def maximise(n, k, A, C, D, xlim, ylim):
    """Use zero-mean old columns. A,C,D are old centred sums times T."""
    T = n + k
    L, U = xlim
    l, h = ylim
    best = None

    def offer(desc, blocks, xx, yy, xy):
        nonlocal best
        assert xx > 0 and yy > 0
        q = sign(xy) * xy * xy / (xx * yy)
        assert -1 <= q <= 1
        if best is None or best.signed_square < q:
            best = Endpoint(q, tuple(block for block in blocks if block[0]), desc)

    # Sorted corners, p upper x's. For each p, vary q upper y's over two ranges.
    y0 = C + k * n * l * l
    dy = h - l
    y1 = T * dy * (h + l) - 2 * k * l * dy
    y2 = -dy * dy
    for p in range(k + 1):
        sx = (k - p) * L + p * U
        xx = A + T * ((k - p) * L * L + p * U * U) - sx * sx
        base = D + n * sx * l
        for low, high, active in [(0, p, U), (p, k, L)]:
            intercept = base if low == 0 else base + T * dy * (U - L) * p
            slope = dy * (T * active - sx)
            qs = {low, high}
            slope_der = slope * y1 - 2 * intercept * y2
            if slope_der:
                t = (intercept * y1 - 2 * slope * y0) / slope_der
                if low < t < high:
                    qs.update([t // 1, t // 1 + 1])
            for q in sorted(qs):
                blocks = [
                    (k - max(p, q), L, l),
                    (max(q - p, 0), L, h),
                    (max(p - q, 0), U, l),
                    (min(p, q), U, h),
                ]
                offer(
                    "corner",
                    blocks,
                    xx,
                    y0 + y1 * q + y2 * q * q,
                    intercept + slope * q,
                )

    # If no corner has positive numerator, no completion does.
    if best.signed_square <= 0 or best.signed_square == 1:
        return best

    def admissible(t, I):
        return I[0] <= t <= I[1]

    # A single location on the boundary, repeated k times.
    if D > 0:
        for swap in [False, True]:
            fixed, free, V = (xlim, ylim, C) if not swap else (ylim, xlim, A)
            for val in fixed:
                v = V * val / D
                if admissible(v, free):
                    x, y = (v, val) if swap else (val, v)
                    offer(
                        "one edge",
                        [(k, x, y)],
                        A + n * k * x * x,
                        C + n * k * y * y,
                        D + n * k * x * y,
                    )
    if L == U or l == h:
        return best

    for p in range(1, k):
        q = k - p
        a, b, c = p * (n + q), -p * q, q * (n + p)

        def dot(x, y, a=a, b=b, c=c):
            return (a * x[0] + b * x[1]) * y[0] + (b * x[0] + c * x[1]) * y[1]

        def propose(name, x, y, p=p, q=q):
            offer(
                name,
                [(p, x[0], y[0]), (q, x[1], y[1])],
                A + dot(x, x),
                C + dot(y, y),
                D + dot(x, y),
            )

        # Both free coordinates belong to the same column, or one point is a corner.
        for swap in [False, True]:
            fixed, free, V = (xlim, ylim, C) if not swap else (ylim, xlim, A)
            if D > 0:
                v = tuple(V * t / D for t in fixed)
                if all(admissible(t, free) for t in v):
                    propose("parallel", v if swap else fixed, fixed if swap else v)
            for i in [0, 1]:
                e = [int(i == j) for j in (0, 1)]
                u = list(free)
                u[i] = Q(0)
                v0, v1, v2 = V + dot(u, u), dot(u, e), dot(e, e)
                n0, n1 = D + dot(fixed, u), dot(fixed, e)
                den = n0 * v2 - n1 * v1
                if den:
                    t = (n1 * v0 - n0 * v1) / den
                    if admissible(t, free):
                        u[i] = t
                        propose(
                            "corner and edge",
                            u if swap else fixed,
                            fixed if swap else u,
                        )
        # Two perpendicular edges. The free x and free y occur in opposite groups.
        for i in [0, 1]:
            j = 1 - i
            e = [int(i == t) for t in (0, 1)]
            f = e[::-1]
            x, y = list(xlim), list(ylim)
            x[i] = y[j] = Q(0)
            G = ((A + dot(x, x), dot(x, e)), (dot(x, e), dot(e, e)))
            H = ((C + dot(y, y), dot(y, f)), (dot(y, f), dot(f, f)))
            B = ((D + dot(x, y), dot(x, f)), (dot(e, y), dot(e, f)))
            candidate = lines(G, B, H, xlim, ylim)
            if candidate:
                x[i], y[j], r2 = candidate
                assert D + dot(x, y) > 0
                assert (D + dot(x, y)) * (D + dot(x, y)) == r2 * (A + dot(x, x)) * (
                    C + dot(y, y)
                )
                propose("perpendicular", x, y)
    return best


def from_moments(data, k, xlim, ylim):
    """Return the lower and upper endpoints and their attaining completions."""
    n, sx, sy, xx, yy, xy = data
    if not isinstance(k, int) or not isinstance(n, int) or n < 2 or k < 1:
        raise ValueError("Require at least two observations and at least one addition")
    sx, sy, xx, yy, xy = map(rational, (sx, sy, xx, yy, xy))
    mx, my = sx / n, sy / n
    A, C, D = [(n + k) * t for t in (xx - mx * sx, yy - my * sy, xy - mx * sy)]
    if A <= 0 or C <= 0 or D * D > A * C:
        raise ValueError("Invalid scatter or constant column")
    u = tuple(x - mx for x in interval(xlim))
    v = tuple(y - my for y in interval(ylim))

    def endpoint(s):
        e = maximise(n, k, A, C, s * D, u, v if s == 1 else (-v[1], -v[0]))
        blocks = tuple((m, x + mx, s * y + my) for m, x, y in e.witness)
        return Endpoint(s * e.signed_square, blocks, e.branch)

    return endpoint(-1), endpoint(1)


def bounds(points, k, xlim, ylim):
    return from_moments(statistics(points), k, xlim, ylim)


if __name__ == "__main__":
    result = bounds([(-1, -1), (0, -1), (1, 1)], 2, (-1, 2), (-2, 1))
    for out in result:
        print("signed square", out.signed_square, "branch", out.branch)
        for m, x, y in out.witness:
            print(m, "at", x, y)
