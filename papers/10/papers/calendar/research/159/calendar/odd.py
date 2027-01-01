"""Independent exact checks for the odd-moment argument. Python standard library."""
from fractions import Fraction as F
from math import comb, factorial, prod


def rising(x, n):
    return prod((x + i for i in range(n)), start=F(1))


def binomial(x, n):
    return (-1)**n * rising(-x, n) / F(factorial(n))


def multiply(p, q):
    out = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def polynomial(lambdas):
    p = [F(1)]
    for v in lambdas:
        p = multiply(p, [1, -v])
    return p


def yield_examples():
    # If r scales coincide the sum is gamma(r/2,1). Divide out the
    # common first coefficient to make the entire sequence rational.
    for m in range(1, 9):
        for r in range(m + 1):
            scale = F(9, 16)
            h = [scale**n * rising(F(r+1, 2), n) / rising(F(3, 2), n)
                 if r else F(0) for n in range(5*m + 2)]
            yield [scale]*r + [0]*(m-r), h

    # Two equal gamma halves give an exponential. For distinct scales,
    # partial fractions give the signed mixture of exponentials directly.
    for r in range(2, 6):
        roots = [F(i, r) for i in range(1, r + 1)]
        scales = [x*x for x in roots]
        weights = [prod(a/(a-b) for b in scales if b != a) for a in scales]
        assert sum(weights) == 1
        for zeros in range(3):
            m = 2*r + zeros
            h = [sum(w*x**(2*n+1) for w, x in zip(weights, roots))
                 for n in range(5*m + 2)]
            yield scales*2 + [0]*zeros, h


def check_recurrence():
    cases = checks = bad = 0
    for lambdas, h in yield_examples():
        cases += 1
        m = len(lambdas)
        p = polynomial(lambdas)
        for n in range(m, len(h)):
            q = n + F(1, 2)
            assert sum(p[j]*(q - F(j, 2))*h[n-j] for j in range(m+1)) == 0
            checks += 1
            bad += sum(p[j]*(q-j)*h[n-j] for j in range(m+1)) != 0
    assert bad
    print("Exact gamma and exponential-mixture examples", cases)
    print("Recurrence coefficients checked", checks)
    print("Failures with q-j in place of q-j/2", bad)


def check_distinct():
    # Direct binomial integration of (1-sum (1-lambda_i)D_i)^q.
    # D is Dirichlet(1/2,...,1/2). No half-integer recurrence is used.
    # Omit the common isotropic h_(1/2) multiplier throughout.
    terms = 80
    checks = 0
    for m in range(2, 8):
        scales = [1-F(i, 2*m) for i in range(1, m+1)]
        p = polynomial(scales)
        alpha = F(m, 2)
        coeff = [1]
        for a in scales:
            coeff = multiply(coeff, [F(comb(2*j, j), 4**j)*(1-a)**j
                                      for j in range(terms)])[:terms]
        moments = [c*factorial(j)/rising(alpha, j) for j, c in enumerate(coeff)]
        h, err = [], []
        for n in range(4*m):
            q = n + F(1, 2)
            factor = rising(alpha + F(1, 2), n)/rising(F(3, 2), n)
            b, value = F(1), F(0)
            for j, moment in enumerate(moments):
                value += b * moment
                b *= (j-q)/(j+1)
            h.append(factor * value)
            # Beyond terms > q the absolute binomial coefficients fall.
            err.append(factor * abs(b) * F(2, 2**terms))
            assert err[-1] < F(1, 10**20)
            if n >= m:
                weights = [c * (q-F(j, 2)) for j, c in enumerate(p)]
                residual = sum(w*h[n-j] for j, w in enumerate(weights))
                bound = sum(abs(w)*err[n-j] for j, w in enumerate(weights))
                assert abs(residual) <= bound
                checks += 1
    print("Distinct-scale recurrence enclosures", checks)
    print("Each normalized input error below 1e-20 by a rational tail bound")


def check_geometry():
    # In dimension 2, orthogonal lines give W=(1+|cos(2u)|)/2.
    # Keep rational and 1/pi terms separate. In dimension 4, orthogonal
    # planes give W uniform on [1/2,1]. Add shared or unused coordinates
    # by splitting squared spherical radii with the Dirichlet law.
    order, checks = 16, 0
    for m, part in [(1, 0), (1, 1), (2, 0)]:
        if m == 1:
            cosine = [F(1-part), F(2*part)]
            for n in range(2, order + 1):
                cosine.append(F(n-1, n)*cosine[-2])
            base = [sum(comb(n, j)*cosine[j] for j in range(n+1)) / 2**n
                    for n in range(order + 1)]
            h = [2*part*factorial(n)/rising(F(3, 2), n) for n in range(order)]
        else:
            base = [(2-F(1, 2**n))/(n+1) for n in range(order + 1)]
            h = [1]*order
        for shared, spare in [(0, 0), (0, 3), (2, 0)]:
            k, d = m+shared, 2*m+shared+spare
            powers = []
            for n in range(order + 1):
                weighted = sum(comb(n, j)*rising(F(m), j)*
                               rising(F(shared, 2), n-j)*base[j] for j in range(n+1))
                powers.append(weighted * (-2)**n / factorial(n))
            prefactor = [2**n * binomial(F(k, 2), n) for n in range(order + 1)]
            lhs = multiply(prefactor, powers)
            for j in range(1, order + 1):
                rhs = F(0)
                for n in range((j+1)//2):
                    u = j-2*n-1
                    rhs -= ((-1)**n * F(comb(2*n, n), 4**n) * h[n] *
                            2**u * binomial(-n-F(1, 2), u))
                assert lhs[j] == rhs, (m, k, d, j, part)
                checks += 1
    print("Transform coefficients checked from spherical geometry", checks)


if __name__ == "__main__":
    check_recurrence()
    check_distinct()
    check_geometry()
