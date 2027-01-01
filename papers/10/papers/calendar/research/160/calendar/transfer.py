"""Negative transfer test on two synthetic calendars only.

Run with NumPy and assertions enabled. Reproduce PCG64 seed 154003 on
two 31-date schedules. The comparison uses a threshold estimated in
each trial. It is a different question from the two fixed-frequency law.
The reference digest is for one bit per trial stored as a byte, A then B.
"""
import math
from fractions import Fraction
from hashlib import sha256

import numpy as np

N, K = 2**18, 388
BATCH = 2048
EXPECTED = "88070315d16e189b83da8a7c7d0da1a9b89a6e51423b6b8e7daa7557df0c5ca4"


def integer_schedules():
    starts = (0, 12, 29, 41, 61, 80, 95, 109, 121)
    blocks = [
        (0, 4, 5) if n == 3 else (0, 3, 5, 6) for n in (3, 3, 4, 4, 3, 4, 4, 3, 3)
    ]
    return [
        np.array(
            [
                s + (g[-1] - x if reverse else x)
                for s, g in zip(starts, blocks)
                for x in (g[::-1] if reverse else g)
            ]
        )
        for reverse in (False, True)
    ]


def replay(t, seed):
    # Shift phase before decomposition. This leaves the projected plane invariant.
    n = len(t)
    ratio = (t - t.mean()) / (t[-1] - t[0])
    phi = np.pi * np.outer(2 * np.arange(K) + 1, ratio) / 5 + 0.325
    X = np.stack((np.cos(phi), np.sin(phi)), axis=2)
    u, s, _ = np.linalg.svd(X - X.mean(1, keepdims=True), full_matrices=False)
    assert min(np.diff(t)) > 0 and s.min() > 1e-8
    basis = np.ascontiguousarray(u.transpose(1, 2, 0).reshape(n, 2 * K))
    stream = np.random.Generator(np.random.PCG64(seed))
    decisions = []
    for batch in range(0, N, BATCH):
        y = stream.standard_normal((BATCH, 31))
        y -= y.mean(axis=1, keepdims=True)
        y /= np.linalg.norm(y, axis=1, keepdims=True)
        projected = y @ basis
        p = np.square(projected[:, :K]) + np.square(projected[:, K:])
        p.sort(axis=1)
        part = p[:, 194:368]
        low = part[:, 0]
        width = (part[:, -1] - low) * 0.1
        assert min(width) > 0
        counts = np.empty((BATCH, 10), dtype=np.int64)
        # Nine cumulative counts give bins 0..8. The last bin includes the right end.
        prior = np.zeros(BATCH, dtype=np.int64)
        for j in range(1, 10):
            nxt = np.count_nonzero(part < (low + j * width)[:, None], axis=1)
            counts[:, j - 1] = nxt - prior
            prior = nxt
        counts[:, 9] = 174 - prior
        use = counts > 0
        x = np.arange(10) + 0.5
        indices = x * use
        logs = np.log(counts, where=use, out=np.zeros_like(indices))
        mean = np.sum(indices, axis=1) / use.sum(1)
        slope = (logs @ x - mean * logs.sum(1)) / (indices @ x - mean * indices.sum(1))
        assert min(abs(slope)) > 1e-12
        threshold = low - width * math.log(1000 * K) / slope
        maximum = p[:, -1]
        assert max(maximum) < 1
        test = ((slope < 0) & (maximum > threshold)).astype(np.uint8)
        decisions.append(test)
    return np.concatenate(decisions)


def main():
    if not __debug__:
        raise SystemExit("Enable assertions.")
    a, b = (replay(t, 154003) for t in integer_schedules())
    assert len(a) == len(b) == N
    assert sha256(a.tobytes()+b.tobytes()).hexdigest() == EXPECTED
    both = int((a & b).sum())
    left, right = int(a.sum()) - both, int(b.sum()) - both
    assert (left, right, both) == (28, 23, 2)
    n = left + right
    p = Fraction(2 * sum(math.comb(n, i) for i in range(min(left, right)+1)), 2**n)
    assert p == Fraction(40521795435417, 70368744177664)
    print("Noise draws", N, "A only", left, "B only", right, "both", both)
    print("Adaptive decision SHA-256", EXPECTED)
    print("Exact two-sided paired probability", p, "rounded to three places", f"{float(p):.3f}")
    print("No difference resolved by this adaptive comparison.")


if __name__ == "__main__":
    main()
