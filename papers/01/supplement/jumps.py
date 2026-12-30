"""Rational tests for records, dyadic cells, rounding, and predictable bets."""
import json
from fractions import Fraction as F
from itertools import combinations, product
from random import Random


def records(m, u):
    last = 0
    times = [0]
    transform = [F(0)]
    energy = [F(0)]
    completed = F(0)
    for i, v in enumerate(m[1:]):
        step = v - m[i]
        transform.append(transform[-1] + (m[i] - m[last]) * step)
        energy.append(energy[-1] + step**2)
        if abs(v - m[last]) >= u:
            completed += (v - m[last])**2
            times.append(i + 1)
            last = i + 1
        assert completed + (v - m[last])**2 == energy[-1] + 2 * transform[-1]
    return times, transform, energy


def jumps(r, eps):
    # Lists may share successive endpoints.
    best = [0]
    for j in range(1, len(r)):
        best.append(max([best[-1]] + [best[i] + 1 for i in range(j)
                                      if abs(r[j] - r[i]) >= eps]))
    return best[-1]


def check_path(m, r):
    error = [(a - b)**2 for a, b in zip(m, r)]
    counts = [0, 0, 0]
    for k in range(2, 8):
        u = F(1, 2**k)
        times, transform, energy = records(m, u)
        peak = max(map(abs, transform))
        h = 8 * (k + 1).bit_length()
        for i, j in combinations(range(len(m)), 2):
            hits = [a for a in times if i < a <= j]
            V = energy[j] - energy[i]
            assert u**2 * len(hits) <= u**2 + V + 4 * peak
            if abs(r[i] - r[j]) >= 8 * u:
                if max(error[i], error[j]) >= 4 * u**2:
                    counts[0] += 1
                elif V >= u**2 / h:
                    counts[1] += 1
                else:
                    assert len(hits) >= 2
                    assert energy[hits[1]] - energy[hits[0]] < u**2 / h
                    counts[2] += 1
        assert u**2 * jumps(r, 8 * u) <= u**2 + energy[-1] + 4 * peak + sum(error) / 2
    return counts


def haar():
    rng = Random(314159)
    n = 7
    levels = [[F(rng.randint(-64, 64), 64) for _ in range(2**n)]]
    for _ in range(n):
        row = levels[-1]
        levels.append([(a + b) / 2 for a, b in zip(row[::2], row[1::2])])
    levels.reverse()
    errors = squares = 0
    totals = [0, 0, 0]
    for index in range(2**n):
        m = [level[index >> (n - j)] for j, level in enumerate(levels)]
        r = [([F(0)] + level)[index >> (n - j)] for j, level in enumerate(levels)]
        errors += sum((a - b)**2 for a, b in zip(r, m))
        squares += m[0]**2 + sum((a - b)**2 for a, b in zip(m, m[1:]))
        totals = [a + b for a, b in zip(totals, check_path(m, r))]
    assert errors <= 49 * squares
    assert squares == sum(a**2 for a in levels[-1])
    assert jumps([0, 1, 0, 1], 1) == 3
    # Force the rare branch of the mixed-scale charging argument.
    u = F(1)
    path = [F(i, 128) for i in range(1025)]
    times, _, energy = records(path, u)
    assert times[0:3] == [0, 128, 256]
    assert energy[-1] < u**2 / 8 and path[-1] == 8 * u
    return dict(paths=2**n, squared_energy=str(squares / 2**n),
                adjacent_error=str(errors / 2**n), charges=totals,
                forced_fast_record=True)


def predictable():
    # Bet decisions may depend on the previous signs only. Compare to a
    # mistaken rule which puts the bet itself inside the interference term.
    q_total = h_total = count = rejected = 0
    for signs in product((-1, 1), repeat=10):
        m = h = bad = prev = 0
        times, values, marks, H, wrong = [], [], [], [], []
        for t, sign in enumerate(signs):
            bet = t % 3 == 0 or signs[t - 1] > 0
            step = sign * (4 if bet else 3)
            if bet:
                times.append(t)
                values.append(m)
                marks.append(sign)
                H.append(h)
                wrong.append(bad)
                prev = sign
            else:
                h += prev * step
            bad += prev * step
            m += step
        diff = [b - a for a, b in zip(values, values[1:])]
        lhs = sum(x * sign for x, sign in zip(diff, marks))
        assert lhs == 4 * len(diff) + H[-1]
        rejected += lhs != 4 * len(diff) + wrong[-1]
        count += len(diff)
        q_total += sum(x**2 for x in diff)
        h_total += h
    assert h_total == 0 and q_total <= 2**10 * 10 * 16
    assert rejected == 2**10
    return dict(paths=1024, consecutive_pairs=count, wrong_timing_rejected=rejected)


def rounding():
    rng = Random(31415)
    e = 0
    eta = F(1, 4)
    # Exact tails T_n=1/(n+10), hence v_n/T_{n+1} <= 1/10.
    for n in range(500):
        v = F(1, n+10) - F(1, n+11)
        u = F(rng.randint(4, 12), 16)
        new = e + ((e <= 0) - u) * v
        assert abs(new) <= max(abs(e) - eta * v, v)
        assert abs(new) <= eta / (2 * (n + 11))
        e = new
    # Neighbouring targets can vary in every digit but the specified one
    # flips. Test every choice of the other six differences.
    count = 0
    for j in range(7):
        for a in product((-1, 0, 1), repeat=6):
            d = a[:j] + (1,) + a[j:]
            assert 15 * abs(sum(x * 16**(6-i) for i, x in enumerate(d))) >= 14 * 16**(6-j)
            count += 1
    return dict(rounding_steps=500, digit_cases=count)


def cells():
    # Prefix sums in two coordinates. A binary counter constructs the
    # largest dyadic cells of every prefix. Compute their total cost both
    # from scratch and as the sum of add and merge payments.
    rng = Random(2026)
    n = 256
    x = [F(rng.randint(1, 16), 8) for _ in range(n)]
    y = [F(rng.randint(-8, 8), 8) for _ in range(n)]
    checks = {}
    for label, g in [('square', lambda a, b: a*a), ('reciprocal', lambda a, b: 1/a),
                     ('product', lambda a, b: a*b), ('abs', lambda a, b: abs(b))]:
        def cost(s, l):
            return l * g(sum(x[s:s+l]) / l, sum(y[s:s+l]) / l)
        stack = []
        seen = set()
        val = total = charge = 0
        for i in range(n):
            previous = val
            val += cost(i, 1)
            charge += abs(cost(i, 1))
            stack.append((i, 1))
            while len(stack) > 1 and stack[-2][1] == stack[-1][1]:
                t, m = stack.pop()
                s, l = stack.pop()
                assert t == s+l and s % (2*l) == 0 and (s, l) not in seen
                seen.add((s, l))
                delta = cost(s, l) + cost(t, l) - cost(s, 2*l)
                if label == 'product':
                    def half_energy(z):
                        return (sum(z[s:t]) - sum(z[t:t+l]))**2 / (2*l)
                    assert 2 * abs(delta) <= half_energy(x) + half_energy(y)
                else:
                    assert delta >= 0
                charge += abs(delta)
                val -= delta
                stack.append((s, 2*l))
            total += abs(val - previous)
            # Reconstruct each prefix from its binary expansion.
            offset = answer = 0
            for k in range(n.bit_length()-1, -1, -1):
                if (i+1) & (1 << k):
                    answer += cost(offset, 1 << k)
                    offset += 1 << k
            assert val == answer and total <= charge
        assert len(seen) == n-1
        checks[label] = dict(prefixes=n, unique_merges=len(seen))
    return checks


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimization flags.")
    print(json.dumps(dict(energy=haar(), bets=predictable(), density=rounding(),
                          dyadic_merges=cells()), indent=2))
