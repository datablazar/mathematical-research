"""Three kinds of requirement sharing one payment total. Finite exact traces."""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
import json

from payments import rank


def check(ok, message):
    if not ok:
        raise AssertionError(message)


@dataclass
class Entry:
    tag: str
    e: int
    reserve: Q
    b: Q
    amount: Q
    fired: bool = False
    before: Q = Q(0)
    other: Q = Q(0)
    estimate: tuple = ()


def trace(delay, out):
    # Rational outputs here are synthetic and need not be consistent names.
    # An entry waits, then issues when its test double gives the relevant data.
    roles = {}
    for e in range(4):
        for j in range(5):
            roles[3*rank(e, j)+1] = ("pair", e, j)
        roles[3*e+2] = ("fast", e, 0)
    for e in range(4):
        for j in range(16):
            roles[3*rank(e, j)] = ("trial", e, j)
    active = {}
    initialisations, counts, trials = Counter(), Counter(), Counter()
    B, P, T, reserved = Q(0), Q(1), Q(1), Q(0)
    allocated = set()
    for stage in range(400):
        for p, (tag, e, j) in sorted(roles.items()):
            if p > stage:
                break
            if tag == "trial" and j != trials[e]:
                continue
            if tag == "pair" and not all(3*rank(e, i)+1 in active and
                                         active[3*rank(e, i)+1].fired for i in range(j)):
                continue
            if p not in active:
                action = "start"
                break
            r = active[p]
            if r.fired:
                if tag == "trial" and e in (0, 2) and (
                        e == 0 or stage >= delay * (j+3)):
                    action = "fail"
                    break
                continue
            if tag == "trial" and (e == 0 or stage >= delay * (7-e)):
                action = "pay"
                break
            if tag == "pair" and stage >= delay * (e+j+2):
                eps = r.b/(8*(e+1))
                r.estimate = P+eps, B+eps
                check(stage >= j and 4*(e+1)*eps < r.b, "pair test")
                action = "pay"
                break
            if tag == "fast" and Q(1, 1 << stage) < r.amount/4:
                r.estimate = T+r.amount/8, Q(1, 1 << stage)
                action = "pay"
                break
        else:
            continue
        if p > stage:
            continue

        out[tag+"_"+action] += 1
        if action == "start":
            code = p, initialisations[p]
            check(code not in allocated, "reused code")
            allocated.add(code)
            extra = counts[e] if tag == "pair" else 0
            factor = Q(1, 1 << (p+initialisations[p]+extra+5))
            initialisations[p] += 1
            cap = min([Q(1)] + [r.b for q, r in active.items() if q < p])
            L = factor*cap
            reserved += L
            if tag == "trial":
                amount, b = L/(p+1), (e+1)*L/(p+1)
            elif tag == "pair":
                amount, b = L/(e+1), L
            else:
                amount, b = L**(p+2), L
            active[p] = Entry(tag, e, L, b, amount)
            for q, r in active.items():
                if q < p:
                    r.other += L
                    check(r.other <= r.b/8, "smaller mark unprotected")
                    out["restraint_checks"] += 1
        elif action == "pay":
            r = active[p]
            r.fired, r.before = True, B
            B += r.b
            if tag == "pair":
                check(r.b <= Q(1, 1 << (counts[e]+5)), "row charge")
                counts[e] += 1
                P += r.amount
            elif tag == "fast":
                T += r.amount
                guess, error = r.estimate
                check(T-guess > error, "failed to escape fast estimate")
                check(r.amount*(r.b/r.amount) == r.b, "wrong factor")
        else:
            r = active.pop(p)
            B += r.reserve - r.b
            trials[e] += 1
        for q in list(active):
            if q > p:
                r = active.pop(q)
                out["cancel_"+r.tag] += 1
                if r.fired and r.tag == "trial":
                    B += r.reserve-r.b
                    out["topups_at_cancel"] += 1
        check(B <= reserved <= Q(1, 8), "total budget")
        for q, r in active.items():
            if r.fired:
                check(B-r.before <= 9*r.b/8, "issue tail")
                out["issue_tail_checks"] += 1
                if r.tag == "pair":
                    u, v = r.estimate
                    check(P-u >= 3*r.b/(4*(r.e+1)), "short numerator")
                    check(0 < B-v < 2*r.b, "long denominator")
                    out["pair_ratio_checks"] += 1
                elif r.tag == "trial" and r.e in (1, 3):
                    c = r.e+1
                    check(c*r.before-r.b+(2*c+2)*c*r.amount > c*B,
                          "large multiplier failed")
                    out["multiplier_checks"] += 1


if __name__ == "__main__":
    out = Counter()
    for delay in (3, 7, 13, 19):
        trace(delay, out)
    for key in ("trial_fail", "pair_pay", "fast_pay", "multiplier_checks",
                "pair_ratio_checks", "topups_at_cancel"):
        check(out[key] > 0, "missing case "+key)
    print(json.dumps(dict(out), indent=2, sort_keys=True))
