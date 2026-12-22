"""Compare paired observations under the correlated six-offer law."""

import numpy as np
from scipy.stats import t
import csv


def compare(root):
    def read(name):
        with open(root / name) as f:
            return {int(a["B"]): a for a in csv.DictReader(f)}

    Y = np.array([[1, 0], [0, 1], [1, 1], [-1, 0], [0, -1], [-1, -1]], float)
    J = np.array([[1, 1], [0, 1], [1, 0], [0, 0], [1, 0], [0, 1]], float)
    assert (J.mean(axis=0) == 0.5).all() and (Y.mean(axis=0) == 0).all()
    S = Y.T @ Y / 6
    C = Y.T @ (J - 0.5) / 6
    W = np.linalg.solve(S, C)
    np.testing.assert_allclose(W, [[2 / 3, 0], [-1 / 3, 0]], atol=1e-14)
    cost = read("prices.csv")
    targets = read("forward.csv")
    logs = {int(b): lp for b, n, lp in np.loadtxt(root / "survival.csv", delimiter=",")}
    rows = []
    for B in [8, 16, 32, 64]:
        n = 64 * B * B
        v = np.loadtxt(
            root / f"paired_{B}.csv", dtype=np.int64, delimiter=",", skiprows=1
        )
        ids, x, y, u1, u2, d, e = v.T
        assert len(v) == 4096 and np.array_equal(ids, np.arange(len(v)))
        assert (
            v.min() >= 0 and np.all((x <= B) & (y <= B) & (x + y >= B)) and v.max() <= n
        )
        assert np.all(
            3 * (2 * d - n) + (2 * e - n) == 4 * (B - x - u1) - 2 * (B - y - u2)
        )
        u = v[:, 3:5] * (B / n)
        P = u @ W
        D = B * (0.5 - v[:, 5:] / n)
        f = targets[B]
        assert int(f["n"]) == n and abs(float(f["log_survival"]) - logs[B]) < 1e-8
        fx = np.array([float(f[key]) for key in ["bu1", "bu2", "dd", "de"]])
        pp = fx[:2] @ W
        obs = np.column_stack([u, D])
        z = (obs.mean(0) - fx) / (obs.std(0, ddof=1) / np.sqrt(len(v)))
        for i, design in enumerate("DE"):
            gap = P[:, i] - D[:, i]
            margin = (
                t.ppf(1 - 0.01 / 16, len(v) - 1) * gap.std(ddof=1) / np.sqrt(len(v))
            )
            rows.append(
                dict(
                    B=B,
                    n=n,
                    design=design,
                    p=P[:, i].mean(),
                    d=D[:, i].mean(),
                    gap=gap.mean(),
                    lo=gap.mean() - margin,
                    hi=gap.mean() + margin,
                    expected_p=pp[i],
                    expected_d=fx[2 + i],
                    expected_gap=pp[i] - fx[2 + i],
                    max_abs_z=abs(z).max(),
                    scaled_extra_cost=float(cost[B]["extra_" + design]),
                )
            )
    with (root / "comparison.csv").open("x", newline="") as f:
        out = csv.DictWriter(f, fieldnames=rows[0].keys(), lineterminator="\n")
        out.writeheader()
        out.writerows(rows)
