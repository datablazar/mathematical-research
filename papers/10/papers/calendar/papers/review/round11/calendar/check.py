"""Retrospective checks for the two fixed frequencies. Run with NumPy and SciPy."""
from fractions import Fraction as F
from itertools import combinations
from math import comb

import numpy as np
from scipy.special import roots_legendre


def log_bound(x):
    """Bracket log((1+x)/(1-x)) using the atanh series, x in (0,1)."""
    s = 2 * sum(x**j / j for j in range(1, 31, 2))
    return s, s + 2*x**31 / (31*(1-x*x))


def atan_bound(x):
    s = sum((-1)**j * x**(2*j+1) / (2*j+1) for j in range(14))
    return s, s + x**29/29


def thresholds():
    # log 80 = 6 log 2 + log(5/4), pi via Machin. Bounds are rational.
    log80 = [6*a + b for a, b in zip(log_bound(F(1, 3)), log_bound(F(1, 9)))]
    pi = [16*a - 4*b for a, b in zip(atan_bound(F(1, 5)), reversed(atan_bound(F(1, 239))))]
    for d, first in [(8, 48262279), (30, 32000906745)]:
        c = 5*d + F(d*(d+2)*(d+4), 9)
        assert all(first-1 < 512*c*c*x < first for x in log80)
        print(f"95% Hoeffding diameter less than pi/2, d={d}, first N={first}")
    for p in pi:
        for x in log80:
            assert 2123 < 64*x/(1-2/p)**2 < 2124
            assert 646156 < 384**2*x < 646157
    print("95% dimension-free bounds first improve at N=2124 and N=646157")
    assert F(13, 1000) < F(13, 973) < F(24, 970) < F(25, 1000)
    print("At 0.42 relative drop vs A from printed bounds lies in (1.3%, 2.5%)")
    p = F(2 * sum(comb(51, j) for j in range(24)), 2**51)
    assert F(575845, 10**6) < p < F(575855, 10**6)
    print(f"Adaptive paired two-sided p from 28 and 23 discordances = {p} = {float(p):.8f}")


def gram(t, f, g):
    # Complex window reconstruction of n^-1 X_f^T X_g.
    w = lambda h: np.mean(np.exp((2j*np.pi*h)*t))
    a = w(g-f) - np.conj(w(f))*w(g)
    b = w(g+f) - w(f)*w(g)
    m = np.array([[(a+b).real, (a+b).imag], [(b-a).imag, (a-b).real]])/2
    def centered(h):
        angles = (t*h % 1)*(2*np.pi)
        x = np.stack((np.cos(angles), np.sin(angles)), axis=1)
        return x - x.mean(axis=0)
    assert np.max(np.abs(m - centered(f).T @ centered(g)/len(t))) < 2e-14
    return m


def centred_modulus(t):
    # Keep a + b*sqrt(3) as two integers. At f=1/4, g=1/3, the
    # entries are cos(f), sin(f), 2*cos(g), 2*sin(g)/sqrt(3).
    def mixed(x, y):
        return len(t)*sum(i*j for i, j in zip(x,y)) - sum(x)*sum(y)
    def cycle(values):
        return [values[k % len(values)] for k in t]
    x, y = cycle((1, 0, -1, 0)), cycle((0, 1, 0, -1))
    z, w = cycle((2, -1, -1)), cycle((0, 1, -1))
    # 2*n^2 times the normalised centred Hermitian product is
    # r+s*sqrt(3)+i*(p+q*sqrt(3)).
    r, s, p, q = mixed(x,z), mixed(y,w), -mixed(y,z), mixed(x,w)
    return r*r+p*p+3*(s*s+q*q), 2*(r*s+p*q)


def geometry(t, f, g):
    a, b, h = gram(t, f, f), gram(t, f, g), gram(t, g, g)
    assert min(np.linalg.eigvalsh(a)) > 0 and min(np.linalg.eigvalsh(h)) > 0
    # Generalised eigenvalues of (B H^-1 B^T, G) give squared cosines.
    roots = np.linalg.eigvals(np.linalg.solve(a, b @ np.linalg.solve(h, b.T)))
    assert np.all(np.isreal(roots))
    roots = roots.real
    assert min(roots) >= 0 and max(roots) <= 1
    return np.sqrt(np.sort(roots)[::-1])


def geometries(t, u, f, g):
    gaps = lambda v: sorted(np.diff(v))
    diffs = lambda v: sorted(y-x for x, y in combinations(v, 2))
    assert gaps(t) == gaps(u) and diffs(t) == diffs(u)
    assert not np.array_equal(t, u) and not np.array_equal(t, u[-1]-u[::-1])
    return geometry(t, f, g), geometry(u, f, g)


def probability(c, t, n, d=30):
    """Numerical control only. Integrate both radial variables analytically."""
    # In each principal plane the powers for a unit vector are
    # [1 + c_i cos(x_i) +/- sin(theta_i) sin(x_i)]/2 in bisector coordinates.
    nodes, weights = roots_legendre(n)
    x = (1 + nodes)*np.pi/2
    weights /= 2
    def block(cosine, y):
        return (1 + cosine*np.cos(y))/2, np.sqrt(1-cosine**2)*np.sin(y)/2
    a, u = block(c[0], x[:, None])
    b, v = block(c[1], x[None, :])
    alpha = np.divide(v, u+v, out=np.zeros_like(u+v), where=(u+v)>0)
    switch = alpha*a + (1-alpha)*b

    # Squared length in all four directions is Beta(2,(d-4)/2).
    # Its upper tail at t/m has primitive m*(1-t/m)_+^((d-2)/2) in m.
    # The split between the two squared lengths is uniform. Integrate on
    # each interval where the larger power is affine in the split.
    exponent = (d-2)/2
    def segment(x, y):
        def positive(q):
            return np.maximum(0, 1-t/np.maximum(q, t))
        def primitive(q):
            return q*positive(q)**exponent
        gap = y-x
        z = positive((x+y)/2)
        out = z**(exponent-1)*(exponent - (exponent-1)*z)
        return np.divide(primitive(y)-primitive(x), gap, out=out,
                         where=np.abs(gap)>1e-7)
    def integrate(sign):
        p, q = a + sign*u, b + sign*v
        # Relative sign equally likely. An opposite sign creates one switch.
        same = segment(q, p)
        opposite = alpha*segment(q, switch) + (1-alpha)*segment(switch, p)
        return float(weights @ ((same+opposite)/2) @ weights)
    r, j = integrate(1), integrate(-1)
    assert abs((r+j) - 2*(1-t)**exponent) < 2e-10
    return r


def check():
    thresholds()
    c = np.array([0, 1, 3, 4, 5, 7, 9, 10, 12])
    d = np.array([0, 1, 3, 5, 6, 8, 9, 10, 12])
    cc, cd = geometries(c, d, 1/4, 1/3)
    assert cc[0] < 12/25 < cd[0] and cc[1] < cd[1]
    print("Nine-visit principal cosines C", cc, "D", cd)
    assert centred_modulus(c) == (1584, -864)
    assert centred_modulus(d) == (2016, -1080)
    assert F(216, (2*9**2)**2) == F(2, 243)
    print("Nine-visit centred Hermitian squared-modulus difference D-C is 2*(2-sqrt(3))/243")
    # Masking every phase must leave C and D indistinguishable.
    for h in (1/4, 1/3, 1/2, 2/3, 7/12, 1/12):
        amplitude = lambda t: abs(np.exp((2j*np.pi*h)*t).mean())
        assert abs(amplitude(c)-amplitude(d)) < 1e-14
    # Global shift and reflection can change phases without changing geometry.
    for other in (c+4, 12-c[::-1]):
        assert np.max(np.abs(cc-geometry(other, 1/4, 1/3))) < 2e-14

    starts = (0, 12, 29, 41, 61, 80, 95, 109, 121)
    sizes = (3, 3, 4, 4, 3, 4, 4, 3, 3)
    offsets = {3: np.array([0, 4, 5]), 4: np.array([0, 3, 5, 6])}
    blocks = [(s, offsets[m]) for s, m in zip(starts, sizes)]
    a = np.concatenate([s+v for s, v in blocks])
    b = np.concatenate([s+v[-1]-v[::-1] for s, v in blocks])
    ca, cb = geometries(a, b, 1/12, 1/4)
    assert np.all(ca < cb) and .911724 < (1+cb[0])/2 < .9117245
    print("31-visit principal cosines A", ca, "B", cb)
    cases = [(.08, (.50593585, .50593596), (.48252490, .48252506), (.02341080, .02341105)),
             (.42, (.000970, .000973), (.000948, .000958), (.000013, .000024))]
    for t, ra, rb, diff in cases:
        for n in (96, 192, 384):
            x, y = probability(ca, t, n), probability(cb, t, n)
            print(f"t={t} n={n} A={x:.12f} B={y:.12f} gap={x-y:.12f} reduction={(x-y)/x:.6%}")
            assert ra[0] < x < ra[1] and rb[0] < y < rb[1] and diff[0] < x-y < diff[1]
        assert abs(probability((1., 1.), t, 192) - (1-t)**14) < 2e-11
        orthogonal = 2*(1-t)**14 - (1-2*t)**14
        assert abs(probability((0., 0.), t, 192) - orthogonal) < 2e-11
    print("Checks passed including coincident and perpendicular plane controls")


if __name__ == "__main__":
    check()
