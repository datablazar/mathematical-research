"""Numerical regression for the positive, nonunit branch of Proposition 5.1.

NumPy only. Compare weighted grouped faces with all labelled faces via
centred QR/SVD. Fixtures have noncollinear fixed rows, so +1 is impossible.
Fail on an unresolved top tie. This does not implement general tie handling
or certify the theorem, bit cost or floating-point decisions.
"""
from itertools import product
import numpy as np


def sites(box):
    x, y = (sorted(set(axis)) for axis in box)
    return (list(product(x, y)) + [(None, b) for b in y if len(x) > 1]
            + [(a, None) for a in x if len(y) > 1])


def choices(box, k, mode):
    faces = sites(box)
    if mode == "labelled":
        for points in product(faces, repeat=k):
            yield [(1, box, p) for p in points]
    else:
        for p in faces:
            yield [(k, box, p)]
        if mode == "grouped":
            for m in range(1, k):
                for p, q in product(faces, repeat=2):
                    yield [(m, box, p), (k-m, box, q)]


def search(fixed, types, mode):
    best = 0.
    winner = None
    for pieces in product(*(choices(box, k, mode) for box, k in types)):
        rows = [(1, None, p) for p in fixed] + sum(pieces, [])
        weights = np.array([w for w, _, _ in rows])

        def basis(axis):
            values = [p[axis] for _, _, p in rows]
            free = [i for i, x in enumerate(values) if x is None]
            base = np.array([0 if x is None else x for x in values], float)
            return np.column_stack([base, np.eye(len(rows))[:, free]]), free

        X, I = basis(0)
        Y, J = basis(1)
        if mode == "labelled":
            U, R = np.linalg.qr(X-X.mean(axis=0))
            V, T = np.linalg.qr(Y-Y.mean(axis=0))
            a, s, b = np.linalg.svd(U.T @ V, full_matrices=False)
            if s[0] < 1e-12:
                continue
            assert len(s) == 1 or s[0]-s[1] > 1e-9
            x, y = np.linalg.solve(R, a[:, 0]), np.linalg.solve(T, b[0])
            value = s[0]
        else:
            K = weights.sum()*np.diag(weights)-np.outer(weights, weights)
            G, H, B = X.T @ K @ X, Y.T @ K @ Y, X.T @ K @ Y
            S = np.linalg.solve(H, B.T)
            L = np.linalg.inv(np.linalg.cholesky(G))
            v, W = np.linalg.eigh(L @ B @ S @ L.T)
            if v[-1] < 1e-12:
                continue
            assert len(v) == 1 or v[-1]-v[-2] > 1e-9
            x = L.T @ W[:, -1]
            y = S @ x
            value = np.sqrt(v[-1])
        if min(abs(x[0]), abs(y[0])) < 1e-10 or x[0]*y[0] < 0:
            continue
        pts = np.column_stack((X @ (x/x[0]), Y @ (y/y[0])))
        if any(not rows[i][1][axis][0] < pts[i, axis] < rows[i][1][axis][1]
               for axis, free in enumerate((I, J)) for i in free):
            continue
        full = np.repeat(pts, weights, axis=0)
        actual = np.corrcoef(full.T)[0, 1]
        assert abs(value-actual) < 1e-9
        if actual > best:
            best, winner = actual, full[len(fixed):]
    assert 0 < best < 1
    return best, winner


def check():
    fixed = [(-1, -1), (0, -1), (1, 1)]
    square = ((0, 1), (0, 1))
    wide = ((0, 3), (-1, 2))
    segment = ((2, 2), (1, 4))
    # Fixtures selected after exploratory searches, not a random sample.
    for k, second, expected in [(3, wide, .952430228581),
                                (3, segment, .953441932520),
                                (2, wide, .965076447241)]:
        types = [(square, k), (second, 4-k)]
        grouped, witness = search(fixed, types, "grouped")
        labelled, _ = search(fixed, types, "labelled")
        tied, _ = search(fixed, types, "tied")
        assert abs(grouped-labelled) < 1e-10 and abs(grouped-expected) < 1e-10
        split = np.ptp(witness[:k], axis=0).max() > 1e-6
        if k == 3:
            assert split and grouped-tied > .0004
        else:
            assert not split and abs(grouped-tied) < 1e-10
        count = len(sites(square))**k * len(sites(second))**(4-k)
        print(f"{count} labelled faces: grouped and QR agree at {grouped:.9f}, tied {tied:.9f}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check()
