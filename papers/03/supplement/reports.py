"""Check finite versions of the rate-to-density construction (Theorem on rates).

An interval report incompatible with the future must lie left of B.
The mutation stops enforcing previous reports to test that the check can fail.
"""
from fractions import Fraction as F
import json


def simulate(enforce=True):
    # Deliberately slow reference sequence and spurious estimates.
    B, c = F(1), 1
    C = c + 1
    stages = 120
    reports, intervals = [], []
    v = b = weighted = F(0)
    index = forced = violations = covered = 0
    k = [0] + [2**(4+i//6) if i % 9 != 1 else 2**(i//18)
               for i in range(1, stages+1)]
    for i in range(1, stages+1):
        # The i-th weighted term is 1/(2i(i+1)) and Z is the other half.
        needed = F(0)
        for n, left, right, q, old in reports:
            if k[i] <= C * 2**(n+1):
                assert q < B
                needed = max(needed, (q+old)/2)
        if i > 1:
            index += 1
            b = 1 - F(1, index+1)
            while enforce and b <= needed:
                forced += 1
                index += 1
                b = 1 - F(1, index+1)
        v = (b + 2*weighted) / C
        if i > 1:
            intervals.append((last_v, v, last_a/(v-last_v), k[i-1]))
        last_v = v
        increment = F(1, 2*i*(i+1))
        last_a = increment / k[i]
        weighted += increment
        for n in range(1, min(i, 5)+1):
            threshold = C * 2**(n+1)
            if k[i] <= threshold:
                continue
            # One tentative report to the left, and an additional one
            # containing B if the rate is genuinely satisfied thereafter.
            q = (b + B) / 2
            reports.append((n, v, v + (q-b)/(2*C), q, b))
            if all(item > threshold for item in k[i:]):
                q = B + F(1, 3)
                reports.append((n, v, v + (q-b)/(2*C), q, b))
    means = [t[2] for t in intervals]
    d = [means[0]/2] + [min(x, y)/2 for x, y in zip(means, means[1:])] + [means[-1]/2]
    for n, left, right, q, old in reports:
        covered += left < B < right
        for j, (a, end, slope, factor) in enumerate(intervals):
            if max(a, left) < min(end, right):
                top = 2*slope - (d[j]+d[j+1])/2
                if left < (a+end)/2 < right and top >= F(1, 2**n):
                    violations += 1
                if enforce:
                    assert 2*slope < F(1, 2**n)
                    assert factor > C * 2**(n+1)
    for l, h, mean in zip(d, d[1:], means):
        peak = 2*mean - (l+h)/2
        assert 0 < peak <= 2*mean and (l+2*peak+h)/4 == mean
    return dict(pieces=len(intervals), reports=len(reports), advances=forced,
                covers_endpoint=covered, violations=violations)


if __name__ == "__main__":
    ok = simulate()
    control = simulate(enforce=False)
    assert ok["violations"] == 0 and ok["covers_endpoint"] > 0
    assert ok["advances"] > 0 and control["violations"] > 0
    print(json.dumps(dict(scheduled=ok, missing_delay=control), indent=2))
