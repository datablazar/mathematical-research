"""Exact checks of centre selection and shell counts.

These finite models test two quantifiers. The comparison at a fixed centre
requires a kernel that does not depend on the residual offset. The two
bounds on shell masses must be used on the correct sides of the split.
"""

from fractions import Fraction as Q
from random import Random


def require(test):
    if not test:
        raise AssertionError("centre or annulus test failed")


def boxes():
    rng = Random(301)
    comparisons = 0
    experiments = 0
    for r in (1, 2, 3, 4, 8, 16):
        width = 2*r+1
        # x belongs to the periodic grid. Offsets and local displacements
        # are integer representatives in the indicated boxes.
        for n in (3, 8, 19, 37):
            zbox = range(-r, r+1)
            vbox = range(-2*r, 2*r+1)
            cost = [{v: rng.randrange(21) for v in vbox} for _ in range(n)]
            for case in ("zero", "mass", "random"):
                kernels = []
                for a in range(n):
                    if case == "zero":
                        coeff = [0]*width
                    elif case == "mass":
                        coeff = [int(y == a % width - r) for y in zbox]
                    else:
                        coeff = [rng.randrange(13) for _ in zbox]
                    total = max(sum(coeff), 1)
                    kernels.append(dict(zip(zbox, (Q(u, total) for u in coeff))))
                lhs = sum(kernels[(x+z) % n][y] * cost[(x+z) % n][y-z]
                          for x in range(n) for z in zbox for y in zbox) / (n*width)
                rhs = Q(0)
                for a in range(n):
                    for v in vbox:
                        entry = sum(kernels[a].get(v+z, Q(0)) for z in zbox)/width
                        # In v-coordinates the comparison measure is uniform
                        # on the larger box, with constant (4r+1)/(2r+1).
                        require(0 <= entry <= Q(4*r+1, width)*Q(1, 4*r+1))
                        rhs += cost[a][v]*entry/n
                        comparisons += 1
                require(lhs == rhs)
                experiments += 1
    print(f"Freezing directions. {experiments} exact changes of centre, {comparisons} entry bounds.")


def failed_swap():
    # Independent uniform x,z mod n and centre a=x+z. Test v=y-z=-a.
    # A unit point mass indexed by a has cost 1/n for any choice y=f(a).
    # Choosing the kernel at x instead allows y=-x and gives cost one.
    for n in (2, 3, 5, 7, 11, 64, 257):
        fixed = wrong = 0
        for x in range(n):
            for z in range(n):
                a = (x+z) % n
                fixed += ((-a-z) % n == -a % n)
                wrong += ((-x-z) % n == -a % n)
        require(fixed == n and wrong == n*n)
    print("Control. Choosing the kernel at the moving point loses factors 2 through 257 on seven grids.")


def annuli():
    # Floor split for non-dyadic as well as exact dyadic A=1/alpha.
    # Normalise squared shell costs by A^(d+1). Bounds for their
    # square roots use the ratio 3/4 per step, since 1/2 < (3/4)^2.
    count = wrong = 0
    for d in (2, 3, 4, 5, 12, 25, 64, 128):
        for m in (d//2+1, d+1):
            for h in (0, 1, 2, 8, 17):
                for t in (Q(1), Q(5, 4), Q(31, 16)):
                    a = 2**h*t
                    for l in range(0, h+13):
                        r = Q(2**l)
                        inner = r**(d-1)*a**2
                        outer = r**(d-2*m)*a**(2*m+1)
                        # Both estimates are valid. The smaller estimate
                        # is essential for summability with this exponent.
                        upper = a**(d+1)*Q(9, 16)**max(h-l, l-h-1)
                        require(min(inner, outer) <= upper)
                        wrong += max(inner, outer) > upper
                        count += 1
    require(0 < wrong < count)
    print(f"Dyadic split. {count} shell costs. Taking the larger estimate fails {wrong} times.")


if __name__ == "__main__":
    boxes()
    failed_swap()
    annuli()
