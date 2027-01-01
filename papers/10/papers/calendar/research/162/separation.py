"""Check separation by interval arithmetic and independent projection quadrature."""
from fractions import Fraction as F
from math import asin, sqrt
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
geometry = runpy.run_path(str(root / "papers/review/round10/independent/stability.py"))
lo, hi = geometry["PI_LO"], geometry["PI_HI"]
cmin = 4/(3*hi) - 8/lo**3
cmax = 4/(3*lo) - 8/hi**3


def check():
    assert F(166, 1000) < cmin < cmax < F(167, 1000)
    tested = comparisons = 0
    for j in range(17):
        g = F(j, 16)
        prev = None
        for i in range(17-j):
            a = F(i, 16)
            _, _, (al, ah), (bl, bh) = geometry["geometry"]((a, a+g))
            low, high = bl-ah**3, bh-al**3
            if j == 0:
                assert low <= 0 <= high
            else:
                assert F(3,32)*g*g < low
                if prev is None:
                    assert low**2 <= cmax**2*g**3 and high**2 >= cmin**2*g**3
                else:
                    assert high < prev and high**2 < cmin**2*g**3
                    comparisons += 1
                prev = low
            # Simultaneous intervals, using cubed/squared comparisons.
            for rad in [F(1, 8), F(1, 10000)]:
                l, h = max(0, al-rad), min(1, ah+rad)
                u, v = max(0, bl-9*rad), min(1, bh+9*rad)
                assert max(0, u-h**3)**2 <= cmax**2*g**3
                assert F(3,32)*g*g <= v-l**3
            tested += 1
    print(f"{tested} rational geometries, {comparisons} strict shifts, {2*tested} interval checks")
    # At g=1 the coefficient 0.166 would fail. A quadratic upper power
    # with coefficient C_* also fails, for example at (0,1/4).
    _, _, (_, ah), (bl, _) = geometry["geometry"]((F(0), F(1,4)))
    assert bl-ah**3 > cmax/16
    print("Rejected a quadratic upper bound with the same coefficient.")


def numerical():
    reference = runpy.run_path(str(root / "research/159/calendar/summaries.py"))["reference"]
    for a, b in [(0, 1), (0, .25), (.25, .5), (.75, 1), (.25, .25), (1, 1)]:
        _, m1, _, m3 = reference([asin(sqrt(x)) for x in (a,b)], 128)
        A = 4*m1-2
        B = 15*A+16-64*m3
        _, _, (al, _), (bl, _) = geometry["geometry"]((F(a), F(b)))
        assert abs(A-float(al)) < 1e-9 and abs(B-float(bl)) < 1e-9
    print("Six direct spherical quadratures in dimension four matched to 1e-9.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check()
    numerical()
