"""Exact checks from sorted dates. Requires SymPy. No study modules."""
from sympy import (Matrix, Rational as R, asin, binomial, cos, det, eye, integrate,
                   ones, pi, simplify, sin, solve, sqrt, symbols, trace, trigsimp,
                   zeros)


def centered(dates, f):
    phases = [2*pi*f*t for t in dates]
    a = Matrix([[cos(x), sin(x)] for x in phases])
    h = eye(len(dates)) - ones(len(dates))/len(dates)
    return h*a, a


def projector(a):
    pinv = ((a.T*a).inv()*a.T).applyfunc(simplify)
    return (a*pinv).applyfunc(simplify), pinv


def derivative(p, pinv, raw, f, j):
    # dP = (I-P) dX X^+ + transpose, X centered. Divide d/dt_j by pi.
    da = zeros(raw.rows, 2)
    da[j, 0], da[j, 1] = -2*f*raw[j, 1], 2*f*raw[j, 0]
    dp = (eye(raw.rows)-p-ones(raw.rows)/raw.rows)*da*pinv
    return (dp + dp.T).applyfunc(simplify)


def nine():
    t = [0, 1, 3, 4, 5, 7, 9, 10, 12]
    f, g = R(1, 4), R(1, 3)
    x, a = centered(t, f)
    y, b = centered(t, g)
    p, px = projector(x)
    q, qy = projector(y)
    # The two nonzero eigenvalues of the 9 by 9 product are squared cosines.
    h = p*q
    one = trace(h)
    two = (one**2-trace(h*h))/2
    assert (one, two) == (R(1, 3), R(1, 39))
    assert 0 < 4*two < one**2 < 1
    columns = []
    for j in (1, 2):
        dh = derivative(p, px, a, f, j)*q + p*derivative(q, qy, b, g, j)
        columns.append(Matrix([trace(dh), one*trace(dh)-trace(h*dh)]))
    jac = Matrix.hstack(*columns).applyfunc(simplify)
    r = sqrt(3)
    target = Matrix([[(33+62*r)/702, (9+11*r)/117],
                     [(105+104*r)/9126, R(5, 338)+2*r/117]])
    assert (jac-target).applyfunc(simplify) == zeros(2)
    assert simplify(det(jac)-(89+12*r)/79092) == 0
    print("Nine visits, determinant divided by pi^2 =", simplify(det(jac)))


def eight():
    d, z = symbols("d z", real=True)
    # 0 < d = asin(2/pi)/6 < pi/12 ensures both lists are strictly increasing.
    e = [R(m, 60) for m in (0, 33, 39, 40, 50, 51, 57, 90)]
    u = d/(2*pi)
    f = [0, u, R(1, 4), R(1, 4)+u, R(1, 2)+u, R(3, 4), R(3, 4)+u, R(3, 2)]
    delta = asin(2/pi)/6
    for t, expected in ((e, z*(z-1)), (f, (z-1+4/pi**2)**2)):
        x = centered(t, 1)[0]
        y = centered(t, 11)[0]
        g, h, w = [(a.T*b).applyfunc(trigsimp).applyfunc(simplify)
                   for a, b in ((x, x), (y, y), (x, y))]
        assert det(g) > 0 and det(h) > 0
        poly = trigsimp(det(z*eye(2)-g.inv()*w*h.inv()*w.T)).subs(d, delta)
        assert simplify(poly-expected) == 0
        print("Eight visits, squared-cosine polynomial =", expected)

    # Compare the first three coefficients of the Gaussian transform in d=7.
    m = (1, *symbols("m1:4"))
    s, angle = symbols("s angle")
    lhs = (1+2*s)*sum(binomial(-R(7, 2), j)*(2*s)**j*m[j] for j in range(4))
    results = []
    for root in (sin(angle), 2/pi):
        a, b = [2/pi*integrate(root**r, (angle, 0, pi/2)) for r in (1, 3)]
        rhs = 1 - a*(s-s**2+3*s**3/2) + b*s**3/2
        results.append(solve([(lhs-rhs).expand().coeff(s, i) for i in (1, 2, 3)],
                             m[1:], dict=True)[0])
    gaps = [simplify(results[1][x]-results[0][x]) for x in m[1:]]
    assert gaps[:2] == [0, 0]
    assert simplify(gaps[2]-4*(pi**2-6)/(693*pi**3)) == 0
    print("Eight visits, moment gaps F minus E =", gaps)


if __name__ == "__main__":
    nine()
    eight()
