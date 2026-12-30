"""Finite exact tests of the weights, rank order and error estimates in clusters.tex.

The stage tests use supplied near observations, not purported tests of totality.
All event sums are integers in units of a common negative power of two.
"""
import json
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations


def prefix_tests():
    # Synthetic runtimes and oracle uses for the first 51 outputs.
    need = [0] + [max((7 * i) % 13, (17 * i) % 23) for i in range(1, 52)]
    indices = []
    for n in range(90):
        last = max(i for i in range(min(n, 51) + 1) if max(need[:i+1]) <= n-i)
        indices.append(last)
    assert set(indices) == set(range(52))
    assert all(b-a in (0, 1) for a, b in zip(indices, indices[1:]))

    # Check binary block spacing symbolically even for impractically large ranks.
    h, previous, prior = 4, 0, 0
    for r in range(1, 101):
        bound = 2**(r-1)
        assert bound == 1 + prior
        prior += bound
        assert h % 2 == 0 and h-r+1 > previous+1
        last = h + 2*r*(bound-1)
        previous = last+r
        h = last + 2*r+2
    return dict(no_skip_steps=len(indices)-1, disjoint_rank_blocks=100)


# A prefix of three levels, with ordinary slots ordered by target then row.
# A zero row denotes the coding rank. The target shifts are dyadics.
SLOTS = [None]
for level in range(1, 4):
    SLOTS.append((level, 0, 0))
    SLOTS.extend((level, row, target) for target in range(1, level+1)
                 for row in range(1, level+1))
SLOTS = SLOTS[:12]
RANKS = range(1, len(SLOTS))
ALPHA = [None, Q(-1, 2), Q(3, 4), Q(0)]
FIRST = [None, 4]
for rank in RANKS:
    FIRST.append(FIRST[rank]+2*rank*2**(rank-1)+2)
PRECISION = FIRST[-1]+2*len(SLOTS)+2


def weight(r, k):
    assert 1 <= k <= 2**(r-1)
    return 1 << (PRECISION-FIRST[r]-2*r*(k-1))


def dyadic_times(w, factor):
    assert w % factor.denominator == 0
    return (w // factor.denominator) * factor.numerator


def sample(n, bits):
    # Surrogate outputs of one nonnegative vector program and one signed program.
    z = n if bits[n-1] else -n
    return Q(n)-Q(bits[0], 2**n), Q(sum(bits), 2**n), Q(z)


def increment(r, bits, w):
    n, row, target = SLOTS[r]
    values = tuple(dyadic_times(w, value) for value in sample(n, bits))
    p = neg = 0
    if row in (2, 3):
        shift = dyadic_times(w, abs(ALPHA[target])/2**row)
        if row == 2 and ALPHA[target] < 0:
            neg = shift
        else:
            p = shift
    return values + (p, neg, w)


def project(row, state):
    x, y, z, p, neg, b = state
    if row == 1:
        return x, y, b
    if row == 2:
        return z+p-neg, b
    assert row == 3
    return z+p, b


def subtract(x, y):
    return tuple(a-b for a, b in zip(x, y))


def estimate(actual, ideal, w, r, observed):
    # Sup norm error after division by w, then error after division by delta B.
    L = 4**r
    bound = 2*(r+1)+int(observed)
    assert ideal[-1] == w and actual[-1] > 0
    assert max(map(abs, subtract(actual, ideal)))*L <= bound*w
    for a, b in zip(actual[:-1], ideal[:-1]):
        # Cancel the dyadic scale before multiplication to keep this test small.
        z = Q(b, w)
        discrepancy = abs(a*z.denominator-z.numerator*actual[-1])
        assert discrepancy*(L-1) <= bound*(r+2)*actual[-1]*z.denominator


def simulate(halts, partial=False, omit_code=False):
    state = (0,)*6
    counts = Counter()
    marked = set()
    actions = []
    cancellations = 0
    for s in range(1, 110):
        bits = tuple(int(t is not None and s >= t) for t in halts)
        for r in RANKS:
            if r > s or r in marked:
                continue
            n, row, target = SLOTS[r]
            if row == 0:
                if not bits[n-1] or omit_code:
                    continue
                observation = None
            else:
                if partial and row == 3 and s >= 24:
                    continue
                if any(SLOTS[q][1] == row and q not in marked for q in range(1, r)):
                    continue
                # Supply a near observation at i=s. The perturbation is strictly
                # inside the allowed radius, with the denominator lowered.
                err = weight(r, 2**(r-1)) // (2*4**r)
                assert err > 0
                observation = tuple(x-err for x in project(row, state))
            counts[r] += 1
            w = weight(r, counts[r])
            change = increment(r, bits[:n], w)
            for i in (0, 1, 3, 4, 5):
                assert state[i] & change[i] == 0
            actions.append((r, state, w, bits[:n], observation, frozenset(marked)))
            state = tuple(a+b for a, b in zip(state, change))
            cancellations += sum(q > r for q in marked)
            marked = {q for q in marked if q < r} | {r}
            break

    true = tuple(int(t is not None) for t in halts)
    if omit_code:
        # Without the coding requirement, the first rank in this tail can
        # have used an obsolete string, giving a genuinely wrong signed slope.
        r, old, w, bits, _, _ = min(actions, key=lambda action: action[0])
        n = SLOTS[r][0]
        assert bits != true[:n]
        hypothetical = increment(r, true[:n], w)
        assert abs(state[2]-old[2]-hypothetical[2])*4**r > 2*(r+1)*w
        return dict(omitted_coding_rank_rejected=1)
    for r in RANKS:
        n, row, _ = SLOTS[r]
        if not row:
            assert bool(state[-1] & weight(r, 1)) == bool(true[n-1])
        elif not (partial and row == 3):
            assert r in marked

    checks = Counter(actions=len(actions), cancellations=cancellations)
    for i, (current, before, _, _, observed, prior_marks) in enumerate(actions):
        tail = actions[i:]
        r, _, w, bits, _, _ = min(tail, key=lambda action: action[0])
        assert sum(q == r for q, *_ in tail) == 1
        n, row, _ = SLOTS[r]
        assert bits == true[:n]
        deviation = subtract(state, before)
        ideal = increment(r, bits, w)
        estimate(deviation, ideal, w, r, False)
        checks['tail_bounds'] += 1
        checks['larger_before_minimum'] += int(r != current)
        if observed is not None and r == current:
            projected = subtract(project(row, state), observed)
            estimate(projected, project(row, ideal), w, r, True)
            checks['protected_observations'] += 1
            checks['negative_shifts'] += int(ideal[4] > 0)
            checks['positive_shifts'] += int(ideal[3] > 0)

        for b in (1, 2, 3, 5, 8):
            J = (b-1).bit_length()
            for R in RANKS:
                if r <= R:
                    if any(0 < SLOTS[q][1] <= J and q not in prior_marks
                           for q in range(1, R+1)):
                        continue
                    assert row == 0 or row > J
                    if 2*b*(r+1) > 4**r:
                        continue
                    loss = 0
                else:
                    loss = 4*b*(1 << (PRECISION-FIRST[R+1]))
                for amount in deviation[3:5]:
                    assert deviation[-1]+loss >= b*amount
                    checks['shift_cut_bounds'] += 1
    return checks


def reordered():
    # At most three terms per exponent. M(k)=2k+4 certifies the small-atom bound.
    exponents = [3+i for i in range(24)]*3
    f = [exponents[(37*i+11) % len(exponents)] for i in range(len(exponents))]
    atoms = [Q(1, 2**e) for e in f]
    T = [sum(atoms[i:], Q(0)) for i in range(len(atoms))]
    good = [T[i] <= Q(1, 2**max(0, (f[i]-4)//2)) for i in range(len(atoms))]
    assert any(good) and not all(good)
    for i in range(len(T)):
        bad_weight = sum(atoms[s] for s in range(i, len(T)) if not good[s])
        assert bad_weight < T[i]**2
    return dict(reordered_tails=len(T), bad_atoms=good.count(False))


def main():
    total = Counter()
    for order in permutations((24, 50, 76)):
        total.update(simulate(order))
        total.update(simulate((order[0], None, order[2]), partial=True))
    for key in ('cancellations', 'negative_shifts', 'positive_shifts', 'larger_before_minimum'):
        assert total[key] > 0
    total.update(simulate((24, None, None), omit_code=True))
    total.update(prefix_tests())
    total.update(reordered())
    print(json.dumps(dict(total), sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
