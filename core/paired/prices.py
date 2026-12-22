"""Log Perron pressures for the six-offer trial."""

import math
import csv
import numpy as np
from scipy.sparse import coo_matrix, eye
from scipy.sparse.linalg import eigs, spsolve
from scipy.optimize import brentq


def model(B):
    """Build raw stock transitions. Marked and unmarked matrices share the domain."""
    states = {
        (x, y): k
        for k, (x, y) in enumerate(
            (x, y) for x in range(B + 1) for y in range(B + 1) if x + y >= B
        )
    }
    offers = [(-1, 0), (0, -1), (-1, -1), (1, 0), (0, 1), (1, 1)]
    rows, cols, ids = [], [], []
    for (x, y), k in states.items():
        for j, (dx, dy) in enumerate(offers):
            end = (min(B, x + dx), min(B, y + dy))
            if end in states:
                rows.append(k)
                cols.append(states[end])
                ids.append(j)

    def submat(mask):
        return coo_matrix(
            (mask.astype(float) / 6, (rows, cols)), shape=(len(states),) * 2
        ).tocsr()

    out = {}
    for design, hits in [("D", [0, 2, 4]), ("E", [0, 1, 5])]:
        mask = np.isin(ids, hits)
        out[design] = submat(mask), submat(~mask)
    assert (sum(out["D"]) - sum(out["E"])).nnz == 0
    return out


def root(K, check):
    n = K.shape[0]
    v0 = np.ones(n)
    vals, vecs = eigs(K, k=1, which="LR", tol=3e-14, v0=v0, ncv=36)
    assert abs(vals[0].imag) < 1e-11 and vals[0].real > 0
    v = np.abs(vecs[:, 0].real)
    if check:
        # Positive shifted inverse step to improve the smallest coordinates.
        v = spsolve((vals[0].real + 2e-7) * eye(n, format="csc") - K.tocsc(), v)
        v /= np.linalg.norm(v)
        assert v.min() > 0
    return vals[0].real, v


def calc(blocks, t, check=False):
    P, N = blocks
    u, d = math.exp(t), math.exp(-t)
    K = u * P + d * N
    deriv = u * P - d * N
    r, v = root(K, check)
    l, w = root(K.T.tocsr(), check)
    Kv = K @ v
    lam = (w @ Kv) / (w @ v)
    width = max(np.ptp(Kv / v), np.ptp((K.T @ w) / w)) if check else None
    if check:
        assert width < 1e-9, width
    assert abs(lam - r) < 1e-10 and abs(lam - l) < 1e-10
    return math.log(lam), (w @ (deriv @ v)) / (w @ Kv), width


def row(B):
    mats = model(B)
    results, spreads = {}, []
    ref = None
    for design in "DE":
        blocks = mats[design]
        p0, g0, spread = calc(blocks, 0.0, True)
        spreads.append(spread)
        if ref is None:
            ref = p0
        assert abs(ref - p0) < 1e-13

        def slope(t):
            return calc(blocks, t)[1]

        bound = 1.0 / B
        for _ in range(10):
            if slope(-bound) < 0 < slope(bound):
                break
            bound *= 2
        else:
            raise ValueError("failed to bracket minimum")
        tilt = brentq(slope, -bound, bound, xtol=5e-14)
        assert slope(tilt - 1e-8) < 0 < slope(tilt + 1e-8)
        p, g, spread = calc(blocks, tilt, True)
        spreads.append(spread)
        if B == 8:
            for t in (0.0, tilt):
                K = math.exp(t) * blocks[0] + math.exp(-t) * blocks[1]
                eig = np.linalg.eigvals(K.toarray())
                assert abs(math.log(max(abs(eig))) - (p if t else p0)) < 1e-12
        assert abs(g) < 1e-10
        results["extra_" + design] = B**2 * (ref - p)
        if design == "E":
            # Avoid cancellation when the two log pressures are close.
            # Integrate the derivative on the very small interval to the optimum.
            a, b, c = (slope(tilt * f) for f in (0.25, 0.5, 0.75))
            coarse = -(B**2) * tilt * (g0 + 4 * b + g) / 6
            fine = -(B**2) * tilt * (g0 + 4 * a + 2 * b + 4 * c + g) / 12
            diff = results["extra_E"]
            assert abs(fine - coarse) < 1e-8 * fine and abs(fine - diff) < 0.01 * fine
            results["extra_E"] = fine
            results["direct_difference_E"] = diff
            results["quadrature_gap_E"] = abs(fine - coarse)
        results["tilt_" + design] = tilt
        results["shortfall_" + design] = -0.5 * B * g0
        results["dlog_" + design] = g
    return dict(
        B=B,
        base=-(B**2) * ref,
        extra_D=results.pop("extra_D"),
        extra_E=results.pop("extra_E"),
        **results,
        max_ratio_spread=max(spreads)
    )


def calculate(out):
    with out.open("x", newline="") as f:
        for B in (8, 16, 32, 64, 128):
            values = row(B)
            if B == 8:
                writer = csv.DictWriter(f, fieldnames=list(values))
                writer.writeheader()
            writer.writerow(values)
            f.flush()
