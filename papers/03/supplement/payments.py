"""Stress accounting in finite schedules. The input programmes are test doubles."""
import json
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q


def rank(e, j):
    return (e+j) * (e+j+1) // 2 + e


@dataclass
class Trial:
    e: int
    p: int
    L: Q
    a: Q
    b: Q
    issued: int = 0
    juniors: Q = Q(0)
    before: Q = Q(0)
    lower: Q = Q(0)


def factor(e, t, s, delay):
    if e == 0:
        return 0  # dummy
    if t * 3 + delay * e > s or (e == 5 and t % 2):
        return None
    return (0, 1, t + 1, 50, 0, 0, 17, 1)[e]


def run(delay, defect=''):
    n = 8
    j, h = Counter(), Counter()
    live, terms, ratios = {}, {}, {}
    codes = set()
    reserved = paid = Q(0)
    stats = Counter()
    for s in range(334):
        eligible = []
        for e in range(n):
            p = rank(e, j[e])
            if p > s:
                continue
            if p not in live:
                eligible.append((p, e, 'prepare', None))
                continue
            r = live[p]
            if not r.issued:
                W = sum((factor(e, t, s, delay) or 0) * a
                        for t, a in terms.items())
                Z = 10 if not e or s >= delay * (n-e) else -1
                if W + Z > (e+1) * paid - r.b:
                    eligible.append((p, e, 'issue', W + Z))
            else:
                k = factor(e, r.issued, s, delay)
                if k is not None and k < (2*(e+1)+2) * (e+1):
                    eligible.append((p, e, 'fail', None))
        if not eligible:
            continue
        p, e, action, val = min(eligible)
        stats[action] += 1
        if action == 'prepare':
            assert (p, h[p]) not in codes, 'reused allocation code'
            codes.add((p, h[p]))
            cap = min([Q(1)] + [r.b for q, r in live.items() if q < p])
            L = Q(1, 1 << (p + h[p] + 5))
            if defect != 'no restraint':
                L *= cap
            h[p] += 1
            a = L / (p + 1)
            live[p] = Trial(e, p, L, a, (e+1) * a)
            reserved += L
            for q, r in live.items():
                if q < p:
                    r.juniors += L
                    assert r.juniors <= r.b / 8, 'junior budget exceeded'
        elif action == 'issue':
            r = live[p]
            r.before, r.lower = paid, val
            t = r.issued = len(terms) + 1
            terms[t] = r.a
            ratios[t] = e+1
            paid += r.b
        else:
            r = live.pop(p)
            j[e] += 1
            ratios[r.issued] = p+1
            paid += r.L-r.b
        for q in list(live):
            if q <= p:
                continue
            r = live.pop(q)
            if defect == 'reset history':
                h[q] = 0
            if r.issued:
                stats['cancel_held'] += 1
                ratios[r.issued] = q+1
                if defect != 'drop top-ups':
                    paid += r.L-r.b
            else:
                stats['cancel_waiting'] += 1
        assert 0 < reserved <= Q(1, 8) and paid <= reserved
        assert paid == sum(a * ratios[t] for t, a in terms.items()), 'unpaid term'
        for r in live.values():
            if not r.issued:
                continue
            assert paid <= r.before + r.b + r.b/8
            c = r.e + 1
            k = factor(r.e, r.issued, s, delay)
            if k is not None and k >= (2*c + 2)*c:
                assert r.lower + k*r.a > c * (r.before + r.b + r.b/8)
                stats['forced_excess'] += 1
    # Terminal payments only at this prefix. No inference of permanence.
    totalA = sum(terms.values())
    A, B = Q(0), Q(0)
    for t, a in terms.items():
        m = min(ratios[u] for u in terms if u >= t)
        assert paid - B >= m * (totalA-A)
        stats['prefix_tail_tests'] += 1
        A += a
        B += a*ratios[t]
    return stats


if __name__ == '__main__':
    counts = sum((run(i) for i in (4, 9, 13, 20)), Counter())
    assert all(counts[key] for key in ('cancel_waiting', 'cancel_held', 'forced_excess'))
    rejected = {}
    for defect in ('no restraint', 'reset history', 'drop top-ups'):
        try:
            run(13, defect)
        except AssertionError as exc:
            rejected[defect] = str(exc)
    assert len(rejected) == 3 and all(rejected.values())
    print(json.dumps(dict(counts=counts, rejected=rejected), indent=2, sort_keys=True))
