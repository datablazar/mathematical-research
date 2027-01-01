"""Exact bounds for Appendix A, using the packaged arcsine integrator."""
from fractions import Fraction as Q
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
core = runpy.run_path(str(root / "papers/review/round10/independent/stability.py"))


def log_bounds(x):
    # log((1+x)/(1-x)), positive terms and a geometric tail.
    total = 2*sum(x**j/j for j in range(1, 41, 2))
    return total, total + 2*x**41/(41*(1-x*x))


# log(80) = 6 log(2) + log(5/4)
LOG = [6*a+b for a,b in zip(log_bounds(Q(1,3)), log_bounds(Q(1,9)))]


def positive(n, a, b):
    # Centred on population A,B. Positivity iff B-36z > (A+4z)^3.
    zl = core["root"](LOG[0]/n)[0]
    zu = core["root"](LOG[1]/n)[1]
    if b[0]-36*zu > (a[1]+4*zu)**3:
        return True
    if b[1]-36*zl <= (a[0]+4*zl)**3:
        return False
    raise ArithmeticError("Refine the enclosures")


def first(pair):
    _, _, a, b = core["geometry"](pair)
    lo, hi = 1, 10**8
    assert not positive(lo,a,b) and positive(hi,a,b)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if positive(mid,a,b):
            hi = mid
        else:
            lo = mid
    assert positive(hi,a,b) and not positive(hi-1,a,b)
    return hi


def incompatible(a,b,z):
    al,ah = max(0,a-4*z),min(1,a+4*z)
    bl,bh = max(0,b-36*z),min(1,b+36*z)
    return al>ah or bl>bh or bh<al**3 or bl>ah


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    for x,y in [(0,1),(0,Q(1,2)),(Q(1,4),Q(3,4))]:
        print(f"Squared sines ({x},{y}), first N for a positive ideal lower limit: {first((Q(x),Q(y)))}")
    assert incompatible(Q(9,10), Q(1,2), Q(1,500))
    assert incompatible(Q(1,10), Q(1,2), Q(1,500))
    assert incompatible(2, 1, Q(1,500))
    for i in range(101):
        a=Q(i,100)
        assert not incompatible(a,a**3,0)
        assert not incompatible(a,a,0)
    print("Rejected three inconsistent boxes and retained both moment boundaries.")
