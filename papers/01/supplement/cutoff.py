"""Finite exact controls for the signed crossing and position arguments."""
from collections import Counter
from fractions import Fraction
from itertools import product
import json


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def positive(value):
    # None represents an incomplete computation or a query beyond the prefix.
    return value if type(value) in (int, Fraction) and value > 0 else None


def greedy_switch(sign, slope, threshold):
    return threshold is not None and -sign * slope > threshold


def long_alternations(counters):
    # Follow the rightmost branch. Its slopes alternate between -4 and 4.
    # Give each left sibling slope 3 times its parent, constant below it.
    # Thus every split is fair and the Lipschitz bound is 12. Compute the
    # known integral directly on the first four left siblings, leaving the
    # last 1/16 of the cell unseen, just as in the certificate formula.
    for bad in (None, 0, -1, Fraction(-1, 3), "1", True):
        require(positive(bad) is None, "invalid threshold accepted")
        counters["invalid_thresholds_rejected"] += 1
    for first, delay in product((-1, 1), (0, 1, 3, 5)):
        sign = -first
        gain = hits = frozen = 0
        choices = {0}
        for depth in range(1, 65):
            slope = first * (-1)**(depth-1) * 4
            known = sum(Fraction(3*slope*(-1)**j, 2**(j+1)) for j in range(4))
            radius = Fraction(12, 16)
            require(abs(slope-known) <= radius, "missing true slope")
            def threshold(i):
                return positive(Fraction(i % 3 + 1, 2) if depth >= i + delay else None)
            v = threshold(hits+1)
            if greedy_switch(sign, slope, v):
                sign *= -1
                gain += 2*sign*slope
                hits += 1
            # Deliberate error: keep looking for the initial sign.
            if greedy_switch(-first, slope, threshold(frozen+1)):
                frozen += 1
            # Independent subsequence search, allowing any depth to be skipped.
            for count in tuple(choices):
                v = threshold(count+1)
                if v is not None and first*(-1)**count*known - radius > v:
                    choices.add(count+1)
            require(max(choices) <= hits, "greedy missed a certified list")
            counters["long_prefixes"] += 1
        expected = 64 - 2*((delay+1)//2)
        require(max(choices) == hits == expected, "long alternation count")
        require(gain == 8*hits, "long switch gain")
        require(frozen < max(choices), "unchanged sign escaped detection")
        counters["frozen_sign_failures"] += 1
        counters["long_max_certified"] = max(counters["long_max_certified"], hits)


def crossing(counters):
    # An exact dyadic slope martingale with two coordinates. Cell indices
    # have the leading 1 sentinel, so integer division by two finds a parent.
    n = 10
    base = 1 << n
    m = {1: (1, 1)}
    for v in range(1, base):
        dx = 1 + v % 4
        dy = (-1)**v * (1 + (3*v) % 5)
        for side, sign in enumerate((-1, 1)):
            x, y = m[v]
            m[2*v + side] = (x + sign*dx, y + sign*dy)
    F = [[0], [0]]
    c = [max(abs(pair[j]) for pair in m.values()) for j in range(2)]
    for v in range(base, 2*base):
        for j in range(2):
            F[j].append(F[j][-1]+m[v][j])

    def ready(leaf, i, depth):
        # The threshold varies by prefix, and cannot be read too soon.
        return positive(None if depth < i else 1 + ((leaf >> (n-i)) % 5))

    drift = Counter()
    for leaf in range(base, 2*base):
        z = leaf-base  # Last available primitive input on this path.
        i, choices, sign = 1, {0}, -1
        last = 1
        gain = 0
        for depth in range(n+1):
            v = leaf >> (n-depth)
            size = 1 << (n-depth)
            a = z//size*size
            x, y = m[v]
            exact = x*y
            if depth:
                u, w = m[v//2]
                drift["tracked"] += sign*(exact-last)
                drift["energy"] += (x-u)**2 + (y-w)**2
            old = sign*exact
            r = ready(leaf, i, depth)
            if greedy_switch(sign, exact, r):
                sign *= -1
                gain += sign*exact - old
                drift["claimed"] += 2*r
                i += 1
            last = exact
            # Enclose each coordinate and evaluate the polynomial on the box.
            ends = []
            for j in range(2):
                h = size-(z-a)
                known = F[j][z]-F[j][a]
                require(abs(size*m[v][j]-known) <= c[j]*h, "invalid enclosure")
                ends.append((known-c[j]*h, known+c[j]*h))
            values = [u*w for u, w in product(*ends)]
            require(min(values) <= size**2*exact <= max(values), "polynomial enclosure")
            counters["boxes"] += 1
            for old_count in list(choices):
                threshold = ready(leaf, old_count+1, depth)
                if threshold is None:
                    continue
                orientation = (-1)**old_count
                if min(orientation*a for a in values) > threshold*size**2:
                    choices.add(old_count+1)
                    counters["certified_extensions"] += 1
                # Dropping the uncertainty altogether can produce a false hit.
                truncated = (F[0][z]-F[0][a])*(F[1][z]-F[1][a])
                if orientation*truncated > threshold*size**2 and orientation*exact <= threshold:
                    counters["uncertainty_failures"] += 1
            require(max(choices) < i, "greedy list failed to dominate certified lists")
        require(gain >= 0, "negative switching gain")
        drift["switches"] += gain
        drift["terminal"] += sign*last+1
        counters["paths"] += 1
        counters["max_greedy"] = max(counters["max_greedy"], i-1)
        counters["max_certified"] = max(counters["max_certified"], max(choices))
    require(drift["switches"] + drift["tracked"] == drift["terminal"], "telescope")
    require(2*abs(drift["tracked"]) <= drift["energy"], "Taylor cost in mean")
    require(drift["switches"] >= drift["claimed"], "underpaid switches")
    counters["aggregate_switch_gain"] = drift["switches"]
    counters["aggregate_threshold_cost"] = drift["claimed"]//2

def budgets(counters):
    # Four priorities, disjoint position lists j = e mod 4. The small
    # increments are for testing the accounting, not asymptotic divergence.
    def cap(j):
        return 4 + (j % 4)

    def quota(j):
        return 2*((cap(j)-2)//2)

    for offset in range(4):
        active = {}
        used = set()
        counts = Counter()
        raw = []
        signs = {}
        for t in range(1, 38):
            # Insert lower requirements after a restart, beyond earlier slots.
            for e in range(1, 5):
                if e in active:
                    continue
                j = e
                while j in used or (e > 1 and j <= active[e-1][0]+e-1):
                    j += 4
                used.add(j)
                active[e] = (j, 1, 0)
                signs[e] = 1
                counts[j] += 1
            v = [Fraction(1, 4), Fraction(1, 4)]
            for e, (j, sig, _) in active.items():
                v[(e+offset) % 2] += Fraction(sig, 1 << (4*j+2))
            raw.append(tuple(v))
            e = 4 - min(3, ((t+offset) & -(t+offset)).bit_length()-1)
            j, sig, hits = active[e]
            require(sig == signs[e], "sign order at a restart")
            signs[e] *= -1
            counts[j] += 1
            if hits+1 == quota(j):
                require(-sig == 1, "unfinished alternating pair")
                active[e] = (j+4, 1, 0)
                require(j+4 not in used, "repeated position")
                used.add(j+4)
                counts[j+4] += 1
                counters["retirements"] += 1
            else:
                active[e] = (j, -sig, hits+1)
            for a in range(e+1, 5):
                counts[active.pop(a)[0]] += 1
                counters["restarts"] += 1
        require(all(counts[j] <= cap(j) for j in counts), "position budget exceeded")
        pair_diffs = [(i, l, max(abs(a-b) for a,b in zip(raw[i], raw[l])))
                      for l in range(len(raw)) for i in range(l)]
        # At each precision the earliest available finishing pair is optimal.
        for k in range(4*max(used)+5):
            total = sum(cap(j) for j in range(1, k//4+1))
            endpoint = jumps = 0
            for i, l, dist in pair_diffs:
                if i >= endpoint and (dist.numerator << k) >= dist.denominator:
                    endpoint = l
                    jumps += 1
            require(jumps <= total, "vector jump cap exceeded")
            counters["precision_checks"] += 1
            counters["counted_jumps"] += jumps


def main():
    counters = Counter()
    crossing(counters)
    long_alternations(counters)
    budgets(counters)
    for name in ("certified_extensions", "uncertainty_failures", "restarts", "retirements"):
        require(counters[name], "degenerate control")
    print(json.dumps(dict(counters), sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
