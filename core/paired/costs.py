"""Independent finite-capacity long-run costs for a target revision rate of 1/2.

The calculation uses the four possible offers directly. The tilt multiplies a
step by exp(t*(2*J-1)). See the cost calculation in README.md.
"""

import math
import csv
import numpy as np
from scipy.sparse import coo_matrix, diags, eye
from scipy.sparse.linalg import eigsh, spsolve
from scipy.optimize import brentq


def moves(B):
    """Build the survival graph directly by offering four equally likely moves."""
    idx = {
        (x, y): i
        for i, (x, y) in enumerate(
            (x, y) for x in range(B + 1) for y in range(B + 1) if x + y >= B
        )
    }
    rows, cols = [], []
    loops = np.zeros((2, len(idx)))
    for (x, y), i in idx.items():
        for axis in (0, 1):
            for delta in (-1, 1):
                q = [x, y]
                q[axis] = min(B, q[axis] + delta)
                if tuple(q) not in idx:
                    continue
                j = idx[tuple(q)]
                if i == j:
                    assert delta == 1
                    loops[axis, i] += 0.25
                else:
                    rows.append(i)
                    cols.append(j)
    P = coo_matrix(
        (np.full(len(rows), 0.25), (rows, cols)), shape=(len(idx), len(idx))
    ).tocsr()
    assert (P - P.T).nnz == 0
    return P, loops


def tilted(data, design, t):
    """Symmetric matrix and derivative. Each reverse pair uses its geometric mean."""
    P, (L, R) = data
    if design == "A" and t == math.inf:
        return P, None
    u, d = math.exp(t), math.exp(-t)
    if design == "A":
        return P + diags((L + R) * d), diags(-(L + R) * d)
    if design == "B":
        return P + diags(L * d + R * u), diags(-L * d + R * u)
    assert design == "C"
    up, down = 0.75 * u + 0.25 * d, 0.25 * u + 0.75 * d
    du, dd = 0.75 * u - 0.25 * d, 0.25 * u - 0.75 * d
    a = math.sqrt(up * down)
    da = 0.5 * (du * down + up * dd) / a
    return P * a + diags((L + R) * down), P * da + diags((L + R) * dd)


def direct_check(data, B=4):
    """Small dense comparison using raw nonsymmetric tilted transactions."""
    states = [(x, y) for x in range(B + 1) for y in range(B + 1) if x + y >= B]
    for design in "ABC":
        for t in (-0.37, 0.0, 0.18, 0.8):
            P = np.zeros((len(states), len(states)))
            for i, (x, y) in enumerate(states):
                for event, after in enumerate(
                    ((x - 1, y), (x, y - 1), (min(B, x + 1), y), (x, min(B, y + 1)))
                ):
                    if after not in states:
                        continue
                    mark = (event in (0, 3)) if design == "B" else (event < 2)
                    p = (0.75 if mark else 0.25) if design == "C" else float(mark)
                    P[i, states.index(after)] += (
                        p * math.exp(t) + (1 - p) * math.exp(-t)
                    ) / 4
            M, _ = tilted(data, design, t)
            r1 = max(abs(np.linalg.eigvals(P)))
            r2 = np.linalg.eigvalsh(M.toarray())[-1]
            assert abs(r1 - r2) < 1e-12, (r1, r2)


def solve(data, design, t, checked=False):
    K, D = tilted(data, design, t)
    # Fixed positive starting vector and largest algebraic eigenvalue.
    r, V = eigsh(K, k=1, which="LA", v0=np.ones(K.shape[0]), tol=1e-14)
    v = abs(V[:, 0])
    if checked:
        # Positive shifted inverse step improves very small boundary coordinates.
        v = spsolve((r[0] + 1.0e-7) * eye(K.shape[0], format="csc") - K.tocsc(), v)
        v /= np.linalg.norm(v)
        assert v.min() > 0
    Kv = K @ v
    lam = (v @ Kv) / (v @ v)
    width = np.ptp(Kv / v) if checked else None
    if checked:
        assert abs(lam - r[0]) < 1e-11 and width < 1e-10
    derivative = ((D @ v) @ v) / (v @ Kv) if D is not None else None
    return math.log(lam), derivative, width


def row(B):
    data = moves(B)
    if B == 4:
        direct_check(data)

    def deriv(t):
        return solve(data, "C", t)[1]

    hi = 0.5 * math.log(3)
    assert deriv(0) < 0 and deriv(hi) > 0
    t = brentq(deriv, 0.0, hi, xtol=2e-14)
    assert deriv(t - 1e-8) < 0 < deriv(t + 1e-8)
    base, _, w0 = solve(data, "A", 0.0, True)
    pA, _, wA = solve(data, "A", math.inf, True)
    pB, gB, wB = solve(data, "B", 0.0, True)
    pC, gC, wC = solve(data, "C", t, True)
    assert abs(gB) < 1e-11 and abs(gC) < 1e-11
    assert abs(pB - base) < 1e-12 and pA < pC < base
    g = B**2
    return dict(
        B=B,
        scaled_base=-g * base,
        extra_A=g * (base - pA),
        extra_B=g * (base - pB),
        extra_C=g * (base - pC),
        tilt_C=t,
        dlog_B=gB,
        dlog_C=gC,
        max_ratio_spread=max(w0, wA, wB, wC),
    )


def calculate(out):
    with out.open("x", newline="") as stream:
        for B in (4, 8, 16, 32, 64, 128):
            values = row(B)
            if B == 4:
                writer = csv.DictWriter(stream, fieldnames=list(values))
                writer.writeheader()
            writer.writerow(values)
            stream.flush()
