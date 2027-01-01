"""Exact two-peak probability enclosures. Run with Python 3.10+."""
from fractions import Fraction as F
from functools import cache
from math import factorial as fac, isqrt
from peaks import LEFT, RIGHT, brackets

T = F(2, 25)


@cache
def moment(i, j):
    # Uniform unit disk. Exponents 2i and 2j.
    return F(fac(2*i)*fac(2*j), 4**(i+j)*fac(i)*fac(j)*fac(i+j+1))


def terms(c):
    # One principal block. Mixed term occurs 2j times.
    for k in range(13):
        for j in range(k//2+1):
            for a in range(k-2*j+1):
                b = k-2*j-a
                yield k, a+j, b+j, (-1/(1-c*c))**k*(2*c)**(2*j)/(fac(a)*fac(b)*fac(2*j))


def union(c, d, t=T):
    if not 0 <= d <= c < 1 or not 0 <= 2*t <= 1-c:
        raise ValueError("Outside the disk formula")
    total = F(0)
    right = list(terms(d))
    weight = [t**k*(fac(12)//fac(12-k)) for k in range(13)]
    for i, a, b, u in terms(c):
        for j, x, y, v in right:
            if i+j > 12:
                break
            total += weight[i+j]*u*v*moment(a,x)*moment(b,y)
    mass = 182*t*t*total
    det = (1-c*c)*(1-d*d)
    h = 10**18
    n = isqrt(h*h*det.numerator//det.denominator)
    assert 0 < n and F(n,h)**2 <= det < F(n+1,h)**2 and mass >= 0
    return 1-mass*h/n, 1-mass*h/(n+1)


def enclosure(dates, small, large):
    brackets(dates, small, large)
    def at(j):
        return union(F(large+j,10**6), F(small+j,10**6))
    return at(1)[0], at(0)[1]


def show(label, bounds):
    lo, hi = bounds
    scale = 10**8
    assert 0 < lo < hi < 1
    print(label, lo*scale//1, -((-hi)*scale//1), "in units of 1e-8")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for t in [F(0), T, F(1,2)]:
        lo, hi = union(F(0), F(0), t)
        assert lo <= 2*(1-t)**14-(1-2*t)**14 <= hi
    try:
        union(F(83,100), F(0), F(1,10))
    except ValueError:
        pass
    else:
        raise AssertionError("Ignored support cutoff")
    a = enclosure(LEFT, 2937, 625939)
    b = enclosure(RIGHT, 21677, 823448)
    gap = a[0]-b[1], a[1]-b[0]
    assert gap[1]-gap[0] < F(1,10000)
    for label, bounds in zip(("A","B","A-B"), (a,b,gap)):
        show(label, bounds)
