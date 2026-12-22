"""Estimate unconditional slopes before any survivor trajectories are drawn."""

import numpy as np
import json


def outcomes():
    # 0..3 = debit at 1, debit at 2, deposit at 1, deposit at 2.
    codes = np.repeat(np.arange(4), 2)
    flip = np.arange(8) % 2
    y = np.array([[1, 0], [0, 1], [-1, 0], [0, -1]], float)[codes]
    j = np.column_stack(
        [codes < 2, (codes == 0) | (codes == 3), (codes < 2) ^ flip]
    ).astype(float)
    return y, j


def fit(counts):
    y, j = outcomes()
    q = counts / counts.sum()
    y = y - q @ y
    j = j - q @ j
    S = (y.T * q) @ y
    C = (y.T * q) @ j
    W = np.linalg.pinv(S, hermitian=True) @ C
    # Influence on the slopes of perturbing the eight outcome probabilities.
    # Means are fitted, and both centred variables have zero mean.
    influence = (y @ np.linalg.inv(S))[:, :, None] * (j - y @ W)[:, None, :]
    return S, C, W, influence


def calibrate(base):
    rng = np.random.Generator(np.random.PCG64(65031201))
    counts = np.zeros(8, np.int64)
    for _ in range(64):
        z = rng.integers(16, size=2**20, dtype=np.uint8)
        counts += np.bincount(2 * (z // 4) + ((z % 4) == 0), minlength=8)
    S, C, W, _ = fit(counts)
    result = {
        "seed": 65031201,
        "draws": int(counts.sum()),
        "counts": counts.tolist(),
        "S": S.tolist(),
        "C": C.tolist(),
        "W": W.tolist(),
    }
    (base / "results/calibration.json").write_text(json.dumps(result, indent=2) + "\n")
