"""Reanalyse existing histories without drawing any more samples."""

import math
import json
import csv
import numpy as np
from scipy.stats import t
from .calibrate import fit


def compare(root):
    r = root / "results"

    def rows(f):
        with open(f) as stream:
            return list(csv.DictReader(stream))

    def save(name, lines):
        with (r / name).open("x", newline="") as f:
            writer = csv.DictWriter(f, fieldnames=lines[0].keys(), lineterminator="\n")
            writer.writeheader()
            writer.writerows(lines)

    cal = json.loads((r / "calibration.json").read_text())
    counts = np.array(cal["counts"])
    S, C, W, infl = fit(counts)
    assert counts.sum() == 2**26 and np.allclose(W, cal["W"])
    Wpop = np.array([[0.5, 0.5, 0.25], [0.5, -0.5, 0.25]])
    targets = {(int(x["B"]), int(x["n"])): x for x in rows(root / "checks/finite.csv")}
    costs = {int(x["B"]): x for x in rows(root / "checks/costs.csv")}
    cells = []
    secondary = []
    counts_check = []
    detail = []
    primary = []
    for B in [4, 8, 16, 32, 64]:
        size = rows(r / f"sizes_{B}.csv")
        assert len(size) == 5
        for i, rec in enumerate(size):
            sampler = rec["sampler"]
            n, total, k = [int(rec[x]) for x in ("n", "assigned", "survivors")]
            m = n // (B * B)
            assert (
                int(rec["B"]) == B
                and n == B * B * [2, 2, 8, 32, 128][i]
                and sampler == ("fair" if i == 0 else "conditional")
            )
            y = np.loadtxt(
                r / f"{sampler}_{B}_{n}.csv", skiprows=1, delimiter=",", dtype=np.int64
            )
            ids, x, z, u1, u2, ka, kb, kc = y.T
            assert (
                y.shape == (k, 8)
                and ids[0] >= 0
                and ids[-1] < total
                and np.all(np.diff(ids) > 0)
            )
            assert (
                np.all((x <= B) & (z <= B) & (x + z >= B) & (u1 + u2 <= n))
                and y.min() >= 0
                and y[:, 5:].max() <= n
            )
            assert np.all(2 * ka - n == 2 * B - x - z - u1 - u2) and np.all(
                2 * kb - n == z - x - u1 + u2
            )
            f = targets[B, n]
            if i == 0:
                assert total == 250000
                p_surv = math.exp(float(f["log_survival"]))
                zscore = (k - total * p_surv) / math.sqrt(total * p_surv * (1 - p_surv))
                counts_check.append(
                    dict(
                        B=B,
                        n=n,
                        assigned=total,
                        live=k,
                        expected=total * p_surv,
                        z=zscore,
                        ok=abs(zscore) <= 5,
                    )
                )
            else:
                assert k == total == min(16384, 131072 // B)
                assert abs(float(rec["log_survival"]) - float(f["log_survival"])) < 1e-8
            u = (B / n) * y[:, 3:5]
            d = B * (0.5 - y[:, 5:] / n)
            p = u @ W
            ideal = u @ Wpop
            assert np.abs(ideal[:, :2] - d[:, :2]).max() <= 0.5 / m + 1e-12
            meta = dict(sampler=sampler, B=B, n=n, m=m, histories=k)
            for key, val in zip(
                ("bu1", "bu2", "da", "db", "dc"), np.column_stack([u, d]).T
            ):
                mean = val.mean()
                se = val.std(ddof=1) / math.sqrt(k)
                expected = float(f[key])
                zscore = (mean - expected) / se
                secondary.append(
                    dict(
                        **meta,
                        outcome=key,
                        mean=mean,
                        se=se,
                        expected=expected,
                        z=zscore,
                        ok=abs(zscore) <= 5,
                    )
                )
            # delta-method variance of the projection of the two estimated slopes on sample mean spills
            a = np.einsum("rjd,j->rd", infl, u.mean(axis=0))
            var_cal = (counts / counts.sum()) @ (a * a) / counts.sum()
            crit = t.ppf(1 - 0.01 / (2 * 45), k - 1)
            for j, design in enumerate("ABC"):
                lo = {}
                hi = {}
                res = {}
                for key, vals in [
                    ("p", p[:, j]),
                    ("d", d[:, j]),
                    ("gap", p[:, j] - d[:, j]),
                ]:
                    mu = vals.mean()
                    var_rep = vals.var(ddof=1) / k
                    extra = 0 if key == "d" else var_cal[j]
                    se = math.sqrt(var_rep + extra)
                    lo[key] = mu - se * crit
                    hi[key] = mu + se * crit
                    res.update(
                        {
                            key: mu,
                            key + "_se": se,
                            key + "_lo": lo[key],
                            key + "_hi": hi[key],
                        }
                    )

                def eq(x):
                    return lo[x] > -0.01 and hi[x] < 0.01

                good_gap = eq("gap")

                def sign(key):
                    return eq(key) if design == "B" else lo[key] > 0

                extra_cost = float(costs[B]["extra_" + design])
                good_cost = (
                    abs(extra_cost) < 1e-6 if design == "B" else extra_cost > 1e-6
                )
                item = dict(
                    **meta,
                    design=design,
                    **res,
                    mean_u1=u[:, 0].mean(),
                    mean_u2=u[:, 1].mean(),
                    frequency=y[:, 5 + j].mean() / n,
                    exact_weights_p=ideal[:, j].mean(),
                    calibration_se=math.sqrt(var_cal[j]),
                    scaled_extra_cost=extra_cost,
                )
                detail.append(item)
                if i == 4:
                    primary.append(
                        dict(
                            **item,
                            gap_ok=bool(good_gap),
                            projection_ok=bool(sign("p")),
                            shortfall_ok=bool(sign("d")),
                            cost_ok=good_cost,
                        )
                    )
            cells.append(meta)
    assert len(primary) == 15 and len(secondary) == 125 and len(counts_check) == 5
    save("primary.csv", primary)
    save("all_horizons.csv", detail)
    save("mean_checks.csv", secondary)
    save("direct_counts.csv", counts_check)
    checks = {
        q: sum(row[q] for row in primary)
        for q in ["gap_ok", "projection_ok", "shortfall_ok", "cost_ok"]
    }
    out = dict(
        primary=checks,
        conditional_paths=sum(
            c["histories"] for c in cells if c["sampler"] == "conditional"
        ),
        conditional_steps=sum(
            c["histories"] * c["n"] for c in cells if c["sampler"] == "conditional"
        ),
        fair_starts=sum(c["assigned"] for c in counts_check),
        fair_survivors=sum(c["live"] for c in counts_check),
        worst_gap_ci=max(max(x["gap_hi"], -x["gap_lo"]) for x in primary),
        worst_projection_change=max(
            abs(x["p"] - x["exact_weights_p"]) for x in primary
        ),
        mean_count=len(secondary),
        mean_ok=int(sum(x["ok"] for x in secondary)),
        max_abs_z=float(max(abs(x["z"]) for x in secondary)),
        count_ok=sum(x["ok"] for x in counts_check),
        count_max_abs_z=max(abs(x["z"]) for x in counts_check),
    )
    (r / "summary.json").write_text(json.dumps(out, indent=2) + "\n")
    return out
